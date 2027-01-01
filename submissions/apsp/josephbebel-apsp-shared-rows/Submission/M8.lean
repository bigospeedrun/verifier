module

public meta import Mathlib.Tactic.Linarith
public meta import Mathlib.Tactic.Positivity
public meta import Mathlib.Tactic.Ring
public meta import Submission.M2
public meta import Submission.M7
set_option autoImplicit true
set_option maxHeartbeats 800000


section

public meta section

/-!
# ShrinkTac: the shared proof-shrink tactic front ends (SHROM + SHRSD)

One module, one header block. Every option defaults to `false`, so importing this module changes
nothing by itself; a module opts in with

    import ShrinkTac
    set_option lincert true      -- LinCertTac: reflective omega certificates
    set_option omega.gen true    -- OmegaGen: generic side-condition lemmas before omega
    set_option omegadecide true  -- ShrinkSD: ground subterms evaluated, `decide` on closed omega goals
    set_option ringshrink true   -- ShrinkSD: `ring1` over abstracted atoms before plain `ring`
    set_option linreal true      -- LinReal: reflective `ring1` (char-0 fields, ℕ) and `linarith`/`nlinarith`
                                 -- certificates (ordered fields, ℕ via casts) with hypothesis prefilter

(also available, not in the standard header: `letshrink`, `nlportfolio`, `shrinksd.cap`).

`omega` elaborators, tried in this order (the later-registered one is tried first):
1. `ShrinkSD.evOmegaDecide` (`omegadecide`): skipped if the goal mentions a knob; on success done,
   otherwise it restores and throws `unsupportedSyntax`. On a non-closed collapsed goal it re-runs
   `omega` with `omegadecide` off, which enters 2.
2. `OmegaGen.evalOmegaGen` (`omega.gen`, `no_fallback`): knob guard, then shape fast paths; when no
   fast path applies it throws `unsupportedSyntax`.
3. `LinCertTac` (`lincert`), then stock `omega`.

OmegaGen sends
knob goals to stock omega (see `OmegaGen.knobby`); omegadecide skips them.
-/

-- ═══ OmegaGen (SHROM) ═══

open Lean Elab Tactic Meta

namespace OmegaGen

register_option omega.gen : Bool := { defValue := false, descr := "generic-lemma fast paths before omega" }

theorem ne_off {b i j : Nat} (h : i ≠ j) : b + i ≠ b + j := fun e => h (Nat.add_left_cancel e)
theorem ne_self_l {b j : Nat} (h : 0 < j) : b ≠ b + j := fun e => by
  have := congrArg (· - b) e; simp at this; exact absurd this.symm (Nat.pos_iff_ne_zero.mp h)
theorem ne_self_r {b j : Nat} (h : 0 < j) : b + j ≠ b := fun e => ne_self_l h e.symm
theorem ne_lit_l {a c m k : Nat} (h : a < c + k) : a ≠ c + m + k := fun e => by
  subst e; exact absurd h (by rw [Nat.add_right_comm]; exact Nat.not_lt.mpr (Nat.le_add_right _ _))
theorem ne_lit_r {a c m k : Nat} (h : a < c + k) : c + m + k ≠ a := fun e => ne_lit_l h e.symm
theorem ne_lit0_l {a c m : Nat} (h : a < c) : a ≠ c + m := fun e => by
  subst e; exact absurd h (Nat.not_lt.mpr (Nat.le_add_right _ _))
theorem ne_lit0_r {a c m : Nat} (h : a < c) : c + m ≠ a := fun e => ne_lit0_l h e.symm

/-- split a hypothesis along `∧` / `∨` (after beta reduction), returning the leaf goals. -/
partial def splitHyp (g : MVarId) (h : FVarId) (budget : IO.Ref Nat) : MetaM (List MVarId) := g.withContext do
  let t := (← whnfR (← instantiateMVars (← h.getType))).headBeta
  if t.isAppOfArity ``And 2 || t.isAppOfArity ``Or 2 then
    if t.isAppOfArity ``Or 2 then
      let b ← budget.get
      if b == 0 then throwError "splitHyp: too many cases"
      budget.set (b - 1)
    let subs ← g.cases h
    let mut out := []
    for sg in subs do
      let mut gs := [sg.mvarId]
      for f in sg.fields do
        let some fv := f.fvarId? | continue
        let mut gs' := []
        for g' in gs do gs' := gs' ++ (← splitHyp g' fv budget)
        gs := gs'
      out := out ++ gs
    return out
  else
    return [← g.replaceLocalDeclDefEq h (← Core.betaReduce (← instantiateMVars (← h.getType)))]

def hasOr (e : Expr) : MetaM Bool := do
  let e ← Core.betaReduce (← instantiateMVars e)
  return (e.find? fun x => x.isAppOfArity ``Or 2).isSome

def isNat (e : Expr) : MetaM Bool := do return (← instantiateMVars (← inferType e)).isConstOf ``Nat


def knobNames : List String :=
  ["srCeilExp2Q", "srCeilExp2", "srTarget2", "srPrimaryBill2", "srBillMargin", "srP2", "srC2", "srNu2",
   "sr2hb2Delta", "sr2LSlack", "sr2lnkrtTuLayK", "srQScale", "fullFoldWitnessPrimeRounds", "kThreshNum"]
def knobNats : List Nat :=
  [68072785, 798180397, 2500000000, 2000000000, 5706459501, 5706459513, 5706459539, 10000000000]

def knobby (e : Expr) : Bool :=
  (e.find? fun x => match x with
    | .const n _ => match n with
      | .str _ s => knobNames.contains s
      | _ => false
    | .lit (.natVal v) => knobNats.contains v
    | _ => false).isSome

initialize registerTraceClass `shrinktac

/-- diagnostics: `set_option trace.shrinktac true` (no IO in this library). -/
def logLine (s : String) : TacticM Unit := do
  trace[shrinktac] s

def strictOpt {α} (g? : Option MVarId) (x : TacticM α) : TacticM α := LinReal.strict g? x

def strict {α} (g : MVarId) (x : TacticM α) : TacticM α := strictOpt (some g) x

/-- a fast path: on any exception (also runtime ones: heartbeats, recursion depth) the state is restored,
the heartbeats it used are given back, and the next `omega` elaborator (lincert, then stock omega) takes the
goal with the budget it would have had without the fast path. -/
def attempt (s : Tactic.SavedState) (x : TacticM Unit) : TacticM Unit := do
  let hb0 ← IO.getNumHeartbeats
  tryCatchRuntimeEx x (fun _ => do s.restore; IO.setNumHeartbeats hb0; throwUnsupportedSyntax)

/-- stock omega on the main goal: lincert and the fast paths off. -/
def stockOmega (tk : Syntax) : TacticM Unit :=
  withOptions (fun o => (o.setBool `lincert false).setBool `omega.gen false) do
    evalTactic (← `(tactic| omega%$tk))

inductive Shape where | ne | budget | negOr | conj | none

def shape (g : MVarId) : MetaM Shape := g.withContext do
  let t ← instantiateMVars (← g.getType)
  if t.isAppOfArity ``And 2 then return .conj
  if t.isAppOfArity ``Ne 3 then
    return if (t.getArg! 0).isConstOf ``Nat then .ne else .none
  if t.isAppOfArity ``LE.le 4 && (t.getArg! 0).isConstOf ``Nat && (t.getArg! 3).isAppOfArity ``HSub.hSub 6 then
    return .budget
  let t' := if t.isAppOfArity ``Not 1 then mkForall `h .default t.appArg! (mkConst ``False) else t
  match t' with
  | .forallE _ a b _ =>
    if b.hasLooseBVars || !b.isConstOf ``False then return .none
    let a ← instantiateMVars a
    if a.isAppOfArity ``Eq 3 && (a.getArg! 0).isConstOf ``Nat then return .ne
    if (← isProp a) && (← hasOr a) then return .negOr
    return .none
  | _ => return .none

@[tactic Lean.Parser.Tactic.omega, no_fallback]
def evalOmegaGen : Tactic
  | `(tactic| omega%$tk $_cfg:optConfig) => do
    unless omega.gen.get (← getOptions) do throwUnsupportedSyntax
    -- an explicit configuration (`omega +splitDisjunctions` etc.) goes to lincert/stock unchanged
    unless _cfg.raw.getArgs.all (·.getNumArgs == 0) do throwUnsupportedSyntax
    let g ← getMainGoal
    -- a goal that still has metavariables after instantiation (e.g. the type of a `(by omega)` argument
    -- elaborated before its `rw`/`exact` has unified it): no fast path, stock omega decides
    if (← instantiateMVars (← g.getType)).hasMVar then
      logLine "MVARS goal stock"
      return ← stockOmega tk
    -- knob guard (only matters when lincert would otherwise certify)
    if LinCertTac.lincert.get (← getOptions) then
      let (gk, hk) ← g.withContext do
        let gk := knobby (← instantiateMVars (← g.getType))
        let mut hk : Array FVarId := #[]
        for d in ← getLCtx do
          if d.isImplementationDetail then continue
          if (← isProp d.type) && knobby (← instantiateMVars d.type) then hk := hk.push d.fvarId
        return (gk, hk)
      if gk then
        logLine "KNOB goal stock"
        return ← stockOmega tk
      if !hk.isEmpty then
        let s0 ← saveState
        try
          let g' ← g.tryClearMany hk
          -- a knob hypothesis that could not be cleared (something depends on it): stock omega
          let left ← g'.withContext do
            return (← getLCtx).any fun d => hk.contains d.fvarId
          if left then throwError "knob hypothesis kept"
          setGoals [g']
          strict g' <| evalTactic (← `(tactic| omega%$tk))
          logLine "KNOB hyps ok"
          return
        catch _ =>
          s0.restore
          logLine "KNOB hyps stock"
          return ← stockOmega tk
    let sh ← shape g
    let s ← saveState
    match sh with
    | .ne =>
      -- a disequality between syntactically equal sides is false: fail now (simp dischargers probe
      -- `Function.update_of_ne` at the written index; stock omega/lincert would search first)
      if ← g.withContext (do
          let t ← instantiateMVars (← g.getType)
          let t := if t.isAppOfArity ``Ne 3 then t else
            match t with | .forallE _ a _ _ => a | _ => t
          if t.isAppOfArity ``Ne 3 || t.isAppOfArity ``Eq 3 then
            return (t.getArg! 1) == (t.getArg! 2)
          return false) then
        throwError "omega: the two sides are equal"
      attempt s do
        strict g <| evalTactic (← `(tactic| first
          | exact OmegaGen.ne_off (by decide) | exact OmegaGen.ne_lit_l (by decide)
          | exact OmegaGen.ne_lit_r (by decide) | exact OmegaGen.ne_lit0_l (by decide)
          | exact OmegaGen.ne_lit0_r (by decide) | exact OmegaGen.ne_self_l (by decide)
          | exact OmegaGen.ne_self_r (by decide)))
        return
    | .budget =>
      attempt s do
        strict g <| evalTactic (← `(tactic| ((try simp only [Nat.sub_sub]); refine Nat.le_sub_of_add_le ?_; omega%$tk)))
        return
    | .negOr =>
      attempt s <| strict g do
        let t ← g.getType
        let g ← if t.isAppOfArity ``Not 1 then g.change (mkForall `h .default t.appArg! (mkConst ``False)) else pure g
        let (h, g1) ← g.intro1
        let leaves ← splitHyp g1 h (← IO.mkRef 32)
        for l in leaves do
          setGoals [l]
          evalTactic (← `(tactic| omega%$tk))
        setGoals []
        return
    | .conj =>
      attempt s <| strict g do
        let t ← instantiateMVars (← g.getType)
        let ga ← mkFreshExprSyntheticOpaqueMVar t.appFn!.appArg!
        let gb ← mkFreshExprSyntheticOpaqueMVar t.appArg!
        g.assign (mkApp4 (mkConst ``And.intro) t.appFn!.appArg! t.appArg! ga gb)
        for l in [ga.mvarId!, gb.mvarId!] do
          setGoals [l]
          evalTactic (← `(tactic| omega%$tk))
        setGoals []
        return
    | .none => throwUnsupportedSyntax
  | _ => throwUnsupportedSyntax

end OmegaGen

-- ═══ ShrinkSD (SHRSD) ═══

open Lean Meta Elab Tactic

namespace ShrinkSD

register_option ringshrink : Bool := { defValue := false, descr := "ring: try ring1 over abstracted atoms first" }

register_option shrinksd.cap : Nat := { defValue := 200000, descr := "heartbeat cap (thousands) of each extra ring/linarith attempt; its heartbeats are given back afterwards" }

def sandbox {α} (x : TacticM α) : TacticM (Option α) := do
  let hb0 ← IO.getNumHeartbeats
  let capOpt := shrinksd.cap.get (← getOptions)
  let cap := if (← readThe Core.Context).maxHeartbeats == 0 then 0 else capOpt * 1000
  let g? := (← getGoals).head?
  let r ← tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => { c with initHeartbeats := hb0, maxHeartbeats := cap })
      (some <$> OmegaGen.strictOpt g? x))
    (fun _ => pure none)
  IO.setNumHeartbeats hb0
  return r

def isAdd (e : Expr) : Bool := e.isAppOfArity ``HAdd.hAdd 6
def isMul (e : Expr) : Bool := e.isAppOfArity ``HMul.hMul 6
def isPow (e : Expr) : Bool := e.isAppOfArity ``HPow.hPow 6

/-- maximal sums in factor/base position (or a whole side), not containing loose bvars. -/
partial def collect (e : Expr) (factor : Bool) (acc : Array Expr) : Array Expr :=
  if factor && isAdd e && !e.hasLooseBVars then
    if acc.contains e then acc else acc.push e
  else if isMul e then
    collect e.appArg! true (collect e.appFn!.appArg! true acc)
  else if isPow e then
    collect e.appFn!.appArg! true acc
  else if isAdd e then
    collect e.appArg! false (collect e.appFn!.appArg! false acc)
  else match e with
    | .app f a => collect a false (collect f false acc)
    | .mdata _ b => collect b false acc
    | _ => acc

/-- let-variables occurring in `e` -/
def letFVars (e : Expr) : MetaM (Array Expr) := do
  let mut r := #[]
  for x in (collectFVars {} e).fvarIds do
    if (← x.getDecl).isLet then r := r.push (.fvar x)
  return r

/-- try `ring1` on `g`'s goal with the terms `ts` abstracted (outermost first). -/
def tryAbstract (g : MVarId) (ts : Array Expr) : TacticM Bool := g.withContext do
  if ts.isEmpty then return false
  let t ← instantiateMVars (← g.getType)
  let tys ← ts.mapM fun t => inferType t
  let saved ← saveState
  let r ← sandbox (do
    let ok ← withLocalDeclsDND (tys.mapIdx fun i ty => (Name.mkSimple s!"_rs{i}", ty)) fun ys => do
      let t' := t.replace fun e => (ts.findIdx? (· == e)).map (ys[·]!)
      unless ← isTypeCorrect t' do return false
      let g' ← mkFreshExprSyntheticOpaqueMVar t'
      setGoals [g'.mvarId!]
      evalTactic (← `(tactic| ring1))
      let p ← instantiateMVars g'
      if p.hasMVar then return false
      let pf := mkAppN (← mkLambdaFVars ys p) ts
      unless ← isDefEq (← inferType pf) t do return false
      g.assign pf
      return true
    if ok then setGoals [] else saved.restore
    return ok)
  match r with
  | some true => return true
  | _ => saved.restore; return false

elab "ring_shrink" : tactic => do
  unless ringshrink.get (← getOptions) do throwError "ringshrink off"
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some (_, l, r) := t.eq? | throwError "not an equation"
  let sums := collect r true (collect l true #[])
  let lets ← g.withContext (letFVars t)
  if ← tryAbstract g (sums ++ lets) then
    OmegaGen.logLine "RINGSHRINK sums"
    return
  -- sums may contain lets; after the sums, abstract the remaining lets too
  if !lets.isEmpty then
    if ← tryAbstract g lets then
      OmegaGen.logLine "RINGSHRINK lets"
      return
  throwError "ring_shrink: no abstraction works"

macro_rules | `(tactic| ring) => `(tactic| ring_shrink)

register_option letshrink : Bool := { defValue := false, descr := "linarith/nlinarith/positivity: first try with let values cleared" }

/-- number of distinct nodes of a term (pointer/structural sharing as in the export). -/
partial def dagNodes (e : Expr) : Nat := (go e |>.run {}).2.size
where go (e : Expr) : StateM (Std.HashSet Expr) Unit := do
  if (← get).contains e then return
  modify (·.insert e)
  match e with
  | .app f a => go f; go a
  | .lam _ t b _ | .forallE _ t b _ => go t; go b
  | .letE _ t v b _ => go t; go v; go b
  | .mdata _ b | .proj _ _ b => go b
  | _ => pure ()

/-- run `stx` (a closing linarith/nlinarith/positivity call) both with every let value cleared and
unchanged; keep the smaller proof (never worse). -/
def withClearedLets (stx : Syntax) : TacticM Unit := do
  unless letshrink.get (← getOptions) do throwUnsupportedSyntax
  let g ← getMainGoal
  let hasLet ← g.withContext do return (← getLCtx).any fun d => d.isLet && !d.isImplementationDetail
  let off : TacticM Unit → TacticM Unit := withOptions (letshrink.set · false)
  if !hasLet then off (evalTactic stx); return
  let s0 ← saveState
  -- attempt 1: cleared lets
  let r1 ← sandbox
    (do off do
          evalTactic (← `(tactic| clear_value *))
          evalTactic stx
        if !(← getGoals).isEmpty then return none
        let p ← instantiateMVars (.mvar g)
        if p.hasMVar then return none
        return some (dagNodes p, ← saveState))
  s0.restore
  off (evalTactic stx)
  let some (some (n1, s1)) := r1 | return
  if !(← getGoals).isEmpty then return
  let p ← instantiateMVars (.mvar g)
  if n1 < dagNodes p then s1.restore


@[tactic Mathlib.Tactic.Positivity.positivity] def evPositivityLS : Tactic := withClearedLets

register_option omegadecide : Bool := { defValue := false, descr := "omega: on a closed goal, try `decide` first" }

/-- `omega` on a goal without free variables (e.g. `5 + max (max 1 2) 3 ≤ 60` after unfolding): `decide`
gives a proof of a few nodes, where omega's case splits on `max`/`min` can cost megabytes. -/
def natOps : List Name := [``HAdd.hAdd, ``HMul.hMul, ``HSub.hSub, ``HDiv.hDiv, ``HMod.hMod, ``HPow.hPow,
  ``Max.max, ``Min.min, ``Nat.succ, ``Nat.max, ``Nat.min]

/-- replace every maximal closed `ℕ` arithmetic subterm (`+ * - / % ^ max min`) by its value (definitional). -/
def collapseGround (t : Expr) : MetaM Expr :=
  Meta.transform t (pre := fun e => do
    if e.hasFVar || e.hasMVar || e.hasLooseBVars then
      return .continue
    let f := e.getAppFn
    let .const c _ := f | return .continue
    unless natOps.contains c do return .continue
    unless e.getAppNumArgs ≥ 1 && (e.getArg! 0).isConstOf ``Nat || c == ``Nat.succ || c == ``Nat.max || c == ``Nat.min do
      return .continue
    let v ← withTransparency .default <| whnf e
    match v.rawNatLit? with
    | some n => return .done (mkNatLit n)
    | none =>
      match (← getNatValue? v) with
      | some n => return .done (mkNatLit n)
      | none => return .continue)
where getNatValue? (v : Expr) : MetaM (Option Nat) := do
  if let some n := v.nat? then return some n
  return none

/-- `omega` with ground subterms evaluated first: on a goal that becomes closed (e.g.
`5 + max (max 1 2) 3 ≤ 60` after unfolding), `decide` gives a proof of a few nodes, where omega's case
splits on `max`/`min` cost megabytes; otherwise omega runs on the collapsed goal (fewer case splits). -/
@[tactic Lean.Parser.Tactic.omega] def evOmegaDecide : Tactic := fun stx => do
  unless omegadecide.get (← getOptions) do throwUnsupportedSyntax
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  -- knob rule: evaluating a closed subterm that mentions a knob would bake its value into the proof
  if OmegaGen.knobby t then throwUnsupportedSyntax
  let s ← saveState
  let off : TacticM Unit → TacticM Unit := withOptions (omegadecide.set · false)
  let r ← sandbox (do
    let t' ← g.withContext (collapseGround t)
    if !t'.hasFVar && !t'.hasMVar then
      if t' != t then replaceMainGoal [← g.replaceTargetDefEq t']
      evalTactic (← `(tactic| decide))
    else
      if t' == t then throwError "no ground subterms"
      replaceMainGoal [← g.replaceTargetDefEq t']
      off (evalTactic stx)
    return (← getGoals).isEmpty)
  if r != some true then s.restore; throwUnsupportedSyntax
  OmegaGen.logLine "OMEGADECIDE ok"

register_option nlportfolio : Bool := { defValue := false, descr := "nlinarith/linarith on `≤`/`<` goals: first try `gcongr <;> omega`-style monotonicity, keep the smaller proof" }

/-- cheap structural alternatives for a closing (n)linarith call: `gcongr` with omega/positivity side goals. -/
def portfolio : List (TacticM Unit) :=
  [ do evalTactic (← `(tactic| (gcongr <;> first | omega | positivity | assumption))) ]

def withPortfolio (stx : Syntax) : TacticM Unit := do
  unless nlportfolio.get (← getOptions) do throwUnsupportedSyntax
  let g ← getMainGoal
  let off : TacticM Unit → TacticM Unit := withOptions (fun o => nlportfolio.set o false)
  let s0 ← saveState
  let mut best : Option (Nat × Tactic.SavedState) := none
  for t in portfolio do
    s0.restore
    let r ← sandbox (do
      off t
      if !(← getGoals).isEmpty then return none
      let p ← instantiateMVars (.mvar g)
      if p.hasMVar then return none
      return some (dagNodes p, ← saveState))
    if let some (some (n, s)) := r then
      if best.all (n < ·.1) then best := some (n, s)
  s0.restore
  off (evalTactic stx)
  let some (n1, s1) := best | return
  if !(← getGoals).isEmpty then return
  let p ← instantiateMVars (.mvar g)
  if n1 < dagNodes p then s1.restore

@[tactic Mathlib.Tactic.linarith] def evLinarithLS : Tactic := withClearedLets
@[tactic Mathlib.Tactic.nlinarith] def evNlinarithLS : Tactic := withClearedLets
@[tactic Mathlib.Tactic.linarith] def evLinarithPF : Tactic := withPortfolio
@[tactic Mathlib.Tactic.nlinarith] def evNlinarithPF : Tactic := withPortfolio

end ShrinkSD

open Lean Meta Simp

/-- `if c then a else b` (or `dite`) whose condition is closed and whose `Decidable` instance
evaluates (by `whnf` at default transparency) to `isTrue`/`isFalse`: reduce definitionally. Pre-order,
so a chain of such `if`s is peeled from the outside, and as a dsimproc it leaves no proof term. -/
dsimproc_decl reduceIteLit (ite _ _ _) := fun e => do
  let_expr ite _ c inst a b ← e | return .continue
  if c.hasFVar || c.hasMVar then return .continue
  let i ← withTransparency .default <| whnf inst
  if i.isAppOf ``Decidable.isTrue then return .visit a
  if i.isAppOf ``Decidable.isFalse then return .visit b
  return .continue

dsimproc_decl reduceDIteLit (dite _ _ _) := fun e => do
  let_expr dite _ c inst a b ← e | return .continue
  if c.hasFVar || c.hasMVar then return .continue
  let i ← withTransparency .default <| whnf inst
  if i.isAppOf ``Decidable.isTrue then return .visit (a.beta #[i.appArg!])
  if i.isAppOf ``Decidable.isFalse then return .visit (b.beta #[i.appArg!])
  return .continue

end
end
