module

public meta import Mathlib.Tactic.Linarith
public meta import Mathlib.Tactic.Ring
public meta import Submission.M6
set_option autoImplicit true
set_option maxHeartbeats 800000


section

public meta section

/-!
# `LinReal` tactic front ends (`set_option linreal true`)

The kernel-facing part (reified expressions, polynomial normaliser, `eq_of_check`, `nat_eq_of_check`,
`unsat`, `natLe`/`natLt`/`natEq`/`natNonneg`) is `LinRealCore`; certificates reference only it. This module
holds the elaborators: `ring1` and `linarith`/`nlinarith` front ends.
No IO: diagnostics are the trace classes
`trace.linreal` and `trace.linreal.debug`.
-/
/-! ## The tactic -/

namespace LinReal
open Lean Meta Elab Tactic Mathlib.Tactic

register_option linreal : Bool := {
  defValue := false, descr := "ring1 (ring, linarith, nlinarith, linear_combination): reflective ℚ-polynomial check over char-0 fields first" }
register_option linreal.verify : Bool := {
  defValue := true, descr := "linreal: isDefEq-check the reified sides against the goal at elaboration time" }

initialize registerTraceClass `linreal
initialize registerTraceClass `linreal.debug

register_option linreal.nlretry : Bool := {
  defValue := true, descr := "linreal: for nlinarith, retry the certificate with the wider (coarse, 2x cap) hypothesis set after a first failure" }
register_option linreal.hbcap : Nat := {
  defValue := 0, descr := "linreal: heartbeat sub-budget (thousands) of every attempt (ring1, each certificate stage, the filtered linarith call) unless a stage sets its own; a failed attempt's heartbeats are always given back, so the stock fallback keeps the declaration's full budget; 0 = the attempt may use the declaration's remaining budget" }
register_option linreal.certcap : Nat := {
  defValue := 0, descr := "linreal: heartbeat cap (thousands) of one certificate attempt; an attempt over the cap falls back to the next stage (its heartbeats are given back, so the declaration's budget is untouched); 0 = no cap (default: a cap of 20000 cut off certificates that succeed and made FrDoneH26 1.7 MB / 30 s instead of 0.64 MB / 20 s)" }

/-- Messages of a successful attempt are kept (warnings); on failure the message log is as before.
Shared by ShrinkTac (`OmegaGen.strictOpt`). -/
def strict {α} (g? : Option MVarId) (x : TacticM α) : TacticM α := do
  let m0 := (← getThe Core.State).messages
  modifyThe Core.State fun s => { s with messages := {} }
  let restoreLog (m : MessageLog) := modifyThe Core.State fun s => { s with messages := m }
  tryCatchRuntimeEx
    (do
      let r ← withoutRecover <| Term.withoutErrToSorry x
      let m1 := (← getThe Core.State).messages
      if m1.hasErrors then throwError "strict: the attempt logged an error"
      if let some g := g? then
        if (← g.isAssigned) then
          let p ← instantiateMVars (.mvar g)
          if p.hasSorry then throwError "strict: the attempt produced sorry"
      restoreLog (m0 ++ m1)
      return r)
    (fun e => do restoreLog m0; throw e)

register_option linreal.kcheck : Bool := {
  defValue := true, descr := "linreal: kernel-check each reflective proof inside its attempt (against a copy of the environment), so that a kernel failure (deep recursion, heartbeats) is a failure of the attempt and the stock tactic runs; off: the kernel first sees it with the whole declaration" }
register_option linreal.kcap : Nat := {
  defValue := 20000, descr := "linreal: kernel heartbeat cap (thousands) for checking one reflective proof (`linreal.kcheck`); the declaration's maxHeartbeats if smaller" }
register_option linreal.kfast : Nat := {
  defValue := 1000, descr := "linreal: kernel heartbeat cap (thousands) for the first, ungeneralised check of a reflective proof; over it (or on any kernel error) the proof is rebuilt over local atoms and checked under `linreal.kcap`" }
register_option linreal.maxsize : Nat := {
  defValue := 20000, descr := "linreal: largest reflective proof (distinct subterms) passed to the kernel; larger: fall back to the stock tactic (traced modules: at most ~1000)" }

/-- number of distinct subterms (DAG size) of a term. -/
partial def dagSize (e : Expr) : Nat := (go e |>.run {}).2.size
where go (e : Expr) : StateM (Std.HashSet Expr) Unit := do
  if (← get).contains e then return
  modify (·.insert e)
  match e with
  | .app f a => go f; go a
  | .lam _ t b _ | .forallE _ t b _ => go t; go b
  | .letE _ t v b _ => go t; go v; go b
  | .mdata _ b | .proj _ _ b => go b
  | _ => pure ()

/-- the kernel's verdict on `pf : ty` now, under `linreal.kcap`, without adding anything: the closed
theorem is checked against a copy of the environment that is then dropped. -/
def kernelCheck (ty pf : Expr) (cap : Nat) : MetaM Unit := do
  let opts ← getOptions
  let ty ← instantiateMVars ty
  let pf ← instantiateMVars pf
  if ty.hasMVar || pf.hasMVar then throwError "linreal: metavariables in the proof"
  let r ← Closure.mkValueTypeClosure ty pf (zetaDelta := true)
  let name ← mkAuxDeclName (kind := `_linreal_kcheck)
  let decl := Declaration.thmDecl { name, levelParams := r.levelParams.toList, type := r.type, value := r.value }
  let cap := if maxHeartbeats.get opts == 0 then cap else min cap (maxHeartbeats.get opts)
  match (← getEnv).addDeclCore (cap * 1000).toUSize (maxRecDepth.get opts).toUSize decl none with
  | .ok _ => pure ()
  | .error e => throwKernelException e

/-- close `g : ty` with the reflective proof `pf` (already kernel-checked by `withGenAtoms`), unless it
is larger than `linreal.maxsize`. -/
def closeChecked (g : MVarId) (ty pf : Expr) : MetaM Unit := do
  let opts ← getOptions
  let pf ← instantiateMVars pf
  let sz := dagSize pf
  trace[linreal.debug] m!"proof size {sz}"
  if sz > linreal.maxsize.get opts && linreal.maxsize.get opts != 0 then
    throwError "linreal: certificate too large ({sz} subterms)"
  g.assign (← mkExpectedTypeHint pf ty)

/-- `x` under `strict`; `none` on any exception (runtime ones included), with the state restored. A failed
attempt is free: its heartbeats are given back, so the next stage (in the end the stock tactic) runs with the
budget it would have had without linreal (round 7: ModSr2StepCorrCostCore, ModPqGather timed out in the stock
`nlinarith` after three failed certificate stages). With `cap > 0` (thousands of heartbeats) the attempt runs
under its own deterministic heartbeat limit, and its heartbeats are given back also on success. -/
def attempt {α} (g? : Option MVarId) (x : TacticM α) (cap : Nat := 0) : TacticM (Option α) := do
  let opts ← getOptions
  let cap := if cap == 0 then linreal.hbcap.get opts else cap
  let s ← saveState
  let hb0 ← IO.getNumHeartbeats
  let capped : TacticM α :=
    if cap == 0 || (← readThe Core.Context).maxHeartbeats == 0 then x
    else withTheReader Core.Context (fun c => { c with initHeartbeats := hb0, maxHeartbeats := cap * 1000 }) x
  let r ← tryCatchRuntimeEx (some <$> strict g? capped) (fun e => do
    s.restore
    trace[linreal.debug] m!"attempt failed: {e.toMessageData}"
    return none)
  if cap != 0 || r.isNone then IO.setNumHeartbeats hb0
  return r

partial def toExprNE : NE → Expr
  | .atom i => mkApp (mkConst ``NE.atom) (mkRawNatLit i)
  | .lit n => mkApp (mkConst ``NE.lit) (mkRawNatLit n)
  | .add a b => mkApp2 (mkConst ``NE.add) (toExprNE a) (toExprNE b)
  | .mul a b => mkApp2 (mkConst ``NE.mul) (toExprNE a) (toExprNE b)
  | .pow a k => mkApp2 (mkConst ``NE.pow) (toExprNE a) (mkRawNatLit k)

partial def toExprE : E → Expr
  | .ncast n => mkApp (mkConst ``E.ncast) (toExprNE n)
  | .atom i => mkApp (mkConst ``E.atom) (mkRawNatLit i)
  | .zero => mkConst ``E.zero
  | .one => mkConst ``E.one
  | .lit n => mkApp (mkConst ``E.lit) (mkRawNatLit n)
  | .add a b => mkApp2 (mkConst ``E.add) (toExprE a) (toExprE b)
  | .sub a b => mkApp2 (mkConst ``E.sub) (toExprE a) (toExprE b)
  | .neg a => mkApp (mkConst ``E.neg) (toExprE a)
  | .mul a b => mkApp2 (mkConst ``E.mul) (toExprE a) (toExprE b)
  | .pow a k => mkApp2 (mkConst ``E.pow) (toExprE a) (mkRawNatLit k)
  | .inv a => mkApp (mkConst ``E.inv) (toExprE a)
  | .div a b => mkApp2 (mkConst ``E.div) (toExprE a) (toExprE b)

/-- a natural numeral `n` (raw literal or `OfNat.ofNat ℕ n _`) -/
def natLit? (e : Expr) : Option Nat :=
  match e.consumeMData with
  | .lit (.natVal n) => some n
  | e' => if e'.isAppOfArity ``OfNat.ofNat 3 then
      match (e'.getArg! 1).consumeMData with
      | .lit (.natVal n) => some n
      | _ => none
    else none

/-- `e` normalises to a monomial (or zero), so `⁻¹`/`/` by it is interpreted -/
def invertible (e : E) : Bool :=
  match e.norm with
  | some p => (pinv p).isSome
  | none => false

/-- reify a `ℕ`-valued term (casts into the field) -/
partial def reifyN (e : Expr) : AtomM NE := do
  let e := e.consumeMData
  let atom : AtomM NE := do
    let (i, _) ← AtomM.addAtom e
    return .atom i
  if let some n := natLit? e then return .lit n
  let args := e.getAppArgs
  -- `args.getD`, not `args[i]!`: the v4.33.1 compiler hoists the `args[0]!` shared by the branches above the
  -- match, so an atom without arguments (`Real.pi`) panicked ("index out of bounds", harmless but logged)
  let arg (i : Nat) : Expr := args.getD i default
  let natT (x : Expr) := x.isConstOf ``Nat
  match e.getAppFn, args.size with
  | .const ``HAdd.hAdd _, 6 => if natT (arg 0) && natT (arg 1) then return .add (← reifyN (arg 4)) (← reifyN (arg 5)) else atom
  | .const ``HMul.hMul _, 6 => if natT (arg 0) && natT (arg 1) then return .mul (← reifyN (arg 4)) (← reifyN (arg 5)) else atom
  | .const ``HPow.hPow _, 6 =>
    if natT (arg 0) && natT (arg 1) then
      match natLit? (arg 5) with
      | some k => return .pow (← reifyN (arg 4)) k
      | none => atom
    else atom
  | _, _ => atom

/-- the head of `e` is an operation that `reify` interprets -/
def interpretedHead (e : Expr) : Bool :=
  match e.getAppFn with
  | .const c _ => c == ``HAdd.hAdd || c == ``HSub.hSub || c == ``HMul.hMul || c == ``HDiv.hDiv ||
      c == ``Neg.neg || c == ``Inv.inv || c == ``HPow.hPow || c == ``Nat.cast || c == ``OfNat.ofNat
  | _ => false

/-- reify an `α`-valued term. Only operations at type `α` are interpreted; everything else is an atom. -/
partial def reify (α : Expr) (e : Expr) : AtomM E := do
  let e := e.consumeMData
  let atom : AtomM E := do
    let (i, _) ← AtomM.addAtom e
    return .atom i
  let isα (t : Expr) : AtomM Bool := do
    if t == α then return true
    withTransparency .instances (isDefEq t α)
  let fn := e.getAppFn
  let .const c _ := fn | do
    -- a `let` variable or other non-constant head: unfold reducibly as `linarith` does
    let e' ← whnfR e
    if e' != e && interpretedHead e' then reify α e' else atom
  let args := e.getAppArgs
  -- `args.getD`, not `args[i]!`: the v4.33.1 compiler hoists the `args[0]!` shared by the branches above the
  -- match, so an atom without arguments (`Real.pi`) panicked ("index out of bounds", harmless but logged)
  let arg (i : Nat) : Expr := args.getD i default
  let same3 : AtomM Bool := do
    return args.size == 6 && (← isα (arg 0)) && (← isα (arg 1)) && (← isα (arg 2))
  match c, args.size with
  | ``HAdd.hAdd, 6 => if ← same3 then return .add (← reify α (arg 4)) (← reify α (arg 5)) else atom
  | ``HSub.hSub, 6 => if ← same3 then return .sub (← reify α (arg 4)) (← reify α (arg 5)) else atom
  | ``HMul.hMul, 6 => if ← same3 then return .mul (← reify α (arg 4)) (← reify α (arg 5)) else atom
  | ``HDiv.hDiv, 6 =>
    if ← same3 then
      let B ← reify α (arg 5)
      -- a non-monomial divisor is an atom (its inverse is then a monomial)
      let B ← if invertible B then pure B else do
        let (i, _) ← AtomM.addAtom (arg 5).consumeMData
        pure (.atom i)
      return .div (← reify α (arg 4)) B
    else atom
  | ``Neg.neg, 3 => if ← isα (arg 0) then return .neg (← reify α (arg 2)) else atom
  | ``Inv.inv, 3 =>
    if ← isα (arg 0) then
      let A ← reify α (arg 2)
      let A ← if invertible A then pure A else do
        let (i, _) ← AtomM.addAtom (arg 2).consumeMData
        pure (.atom i)
      return .inv A
    else atom
  | ``HPow.hPow, 6 =>
    if (← isα (arg 0)) && (← isα (arg 2)) && (arg 1).isConstOf ``Nat then
      match natLit? (arg 5) with
      | some k => return .pow (← reify α (arg 4)) k
      | none => atom
    else atom
  | ``Nat.cast, 3 => if ← isα (arg 0) then return .ncast (← reifyN (arg 2)) else atom
  | ``OfNat.ofNat, 3 =>
    if ← isα (arg 0) then
      match (arg 1).consumeMData with
      | .lit (.natVal 0) => return .zero
      | .lit (.natVal 1) => return .one
      | .lit (.natVal n) => return .lit n
      | _ => atom
    else atom
  | _, _ => do
    -- unfold reducibly only to reach an operation; an atom is kept in its written form (`↑q` rather than
    -- `RatCast.ratCast q`), so that `withGenAtoms` finds its occurrences in the facts
    let e' ← whnfR e
    if e' != e && interpretedHead e' then reify α e' else atom

/-- `ρ` (the `α`-atoms, `0` elsewhere) and `ρN` (the `ℕ`-atoms, `0` elsewhere) -/
def mkCtx (α : Expr) (atoms : Array Expr) : MetaM (Expr × Expr) := do
  let zα ← mkAppOptM ``OfNat.ofNat #[α, mkRawNatLit 0, none]
  let mut xs : Array Expr := #[]
  let mut ns : Array Expr := #[]
  for a in atoms do
    if (← instantiateMVars (← inferType a)).isConstOf ``Nat then
      xs := xs.push zα; ns := ns.push a
    else
      xs := xs.push a; ns := ns.push (mkNatLit 0)
  -- trim trailing dummies
  while ns.size > 0 && ns.back! == mkNatLit 0 do ns := ns.pop
  while xs.size > 0 && xs.back! == zα do xs := xs.pop
  return (← mkListLit α xs.toList, ← mkListLit (mkConst ``Nat) ns.toList)

register_option linreal.gen : Bool := {
  defValue := true, descr := "linreal: generalise the atoms (and the facts about them) in each reflective proof, so that the kernel matches `ρ.getD i 0` against a variable; off: the kernel compares the list lookups with the atoms themselves" }

/-- `x` with every occurrence of the atoms (deepest first; `kabstract` up to instances, since an atom
such as `↑q` may be stored with another instance path than its occurrence) replaced by `zs`. -/
def abstractAtoms (pairs : Array (Expr × Expr)) (x : Expr) : MetaM Expr := do
  let mut t ← instantiateMVars x
  for (a, z) in pairs do
    let t' ← withReducibleAndInstances <| kabstract t a
    if t'.hasLooseBVars then t := t'.instantiate1 z
  return t

/-- Generalise a reflective proof over its atoms. `k zs hs` builds the proof over the local atoms `zs` and
the local facts `hs : factTys[atoms := zs]`; the result is `(fun zs hs => k zs hs) atoms facts`.

Why: the kernel checks `E.eval ρ ρN e ≡ t` by lazy delta reduction, which unfolds the side of greater
definitional height first. With the atoms themselves in `ρ`, that is often the atom's own definition
(round 7: `srExpQ n := (srB n * 31840987 + 99999999) / 100000000` in ModSrOuterMath, `srScale := 1 <<< 82`
in ModSrLedgerEntropy) instead of the list lookup, and evaluating it on an open term runs into
`(kernel) deep recursion` / a kernel timeout, although the elaborator's `isDefEq` accepted it. Over local
variables the lookups reduce to the variables themselves, and the outer application is syntactic.
(LinCertTac does the same for lincert's certificates.) -/
def genProof (atoms facts : Array Expr) (factTys : Array Expr)
    (k : Array Expr → Array Expr → MetaM Expr) : MetaM (Option Expr) := do
  -- only atoms that the kernel could unfold: not a local variable (a `let` variable is unfoldable)
  let isOpen (a : Expr) : MetaM Bool := do
    let a ← instantiateMVars a
    if let .fvar f := a then return (← f.getDecl).isLet
    return true
  let sel ← atoms.filterM isOpen
  if !linreal.gen.get (← getOptions) || sel.isEmpty then return none
  let atomTys ← sel.mapM fun a => do instantiateMVars (← inferType a)
  some <$> withLocalDeclsD (atomTys.map fun t => (`x, fun _ => pure t)) fun zs => do
    let pairs := ((sel.zip zs).qsort fun a b => a.1.approxDepth > b.1.approxDepth)
    let zsAll ← atoms.mapM fun a => do
      match sel.findIdx? (· == a) with
      | some i => pure zs[i]!
      | none => pure a
    -- facts that mention an abstracted atom become local hypotheses; the others stay as they are
    let mut idx : Array Nat := #[]
    let mut tys' : Array Expr := #[]
    for h : i in [:factTys.size] do
      let t := factTys[i]
      let t' ← abstractAtoms pairs t
      if t' == t then continue
      -- abstracting an atom inside a dependent type can be ill-typed: reject (the attempt falls back)
      Meta.check t'
      idx := idx.push i; tys' := tys'.push t'
    withLocalDeclsD (tys'.map fun t => (`h, fun _ => pure t)) fun hs => do
      let mut facts' := facts
      for h : j in [:idx.size] do facts' := facts'.set! idx[j] hs[j]!
      let body ← k zsAll facts'
      let lam ← mkLambdaFVars (zs ++ hs) body
      return mkAppN lam (sel ++ idx.map (facts[·]!))

/-- the reflective proof `k atoms facts` of `goalTy`, kernel-checked now (`linreal.kcheck`): first over the
atoms themselves (the smallest term) under `linreal.kfast`; if the kernel fails or runs over that, rebuilt by
`genProof` and checked under `linreal.kcap`. A kernel failure there throws (the attempt falls back). -/
def withGenAtoms (atoms facts : Array Expr) (factTys : Array Expr) (goalTy : Expr)
    (k : Array Expr → Array Expr → MetaM Expr) : MetaM Expr := do
  let opts ← getOptions
  if !linreal.kcheck.get opts then return ← k atoms facts
  let pf0 ← k atoms facts
  try
    kernelCheck goalTy pf0 (linreal.kfast.get opts)
    return pf0
  catch e =>
    trace[linreal.debug] m!"kernel check over the atoms failed ({e.toMessageData}); generalising"
  match ← genProof atoms facts factTys k with
  | some pf1 =>
    kernelCheck goalTy pf1 (linreal.kcap.get opts)
    trace[linreal.debug] "generalised proof checked"
    return pf1
  | none =>
    -- only local-variable atoms: nothing the kernel could unfold, just a large check
    kernelCheck goalTy pf0 (linreal.kcap.get opts)
    return pf0

/-- `ring1` on `ℕ` -/
def proveEqNat (g : MVarId) (red : TransparencyMode) (ty a b : Expr) : MetaM Unit := do
  let ((A, B), atoms) ← AtomM.run red do
    let A ← reifyN a
    let B ← reifyN b
    return ((A, B), (← get).atoms)
  unless check (.ncast A) (.ncast B) do throwError "linreal: sides differ (ℕ)"
  let eA := toExprNE A
  let eB := toExprNE B
  let pf ← withGenAtoms atoms #[] #[] ty fun zs _ => do
    let ρN ← mkListLit (mkConst ``Nat) zs.toList
    let pairs := ((atoms.zip zs).qsort fun a b => a.1.approxDepth > b.1.approxDepth)
    let a ← abstractAtoms pairs a
    let b ← abstractAtoms pairs b
    if linreal.verify.get (← getOptions) then
      unless ← withTransparency .default (isDefEq (mkApp2 (mkConst ``NE.eval) ρN eA) a <&&>
          isDefEq (mkApp2 (mkConst ``NE.eval) ρN eB) b) do
        throwError "linreal: reified sides not defeq (ℕ)"
    mkExpectedTypeHint (mkApp4 (mkConst ``nat_eq_of_check) ρN eA eB
      (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))) (← mkEq a b)
  closeChecked g ty pf

/-- the reflective proof of `g : a = b`; throws on any failure (nothing assigned then). -/
def proveEq (g : MVarId) (red : TransparencyMode) : MetaM Unit := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let some (α, a, b) := (← whnfR ty).eq? | throwError "linreal: not an equality"
  if α.isConstOf ``Nat then return ← proveEqNat g red ty a b
  let u ← getDecLevel α
  let instF ← synthInstance (mkApp (mkConst ``Field [u]) α)
  let ((A, B), atoms) ← AtomM.run red do
    let A ← reify α a
    let B ← reify α b
    return ((A, B), (← get).atoms)
  unless check A B do
    trace[linreal.debug] m!"RING {ty}\n  A {repr A.norm}\n  B {repr B.norm}\n  ATOMS {atoms.toList}"
    throwError "linreal: sides differ"
  let eA := toExprE A
  let eB := toExprE B
  let pf ← withGenAtoms atoms #[] #[] ty fun zs _ => do
    let (ρ, ρN) ← mkCtx α zs
    let pairs := ((atoms.zip zs).qsort fun a b => a.1.approxDepth > b.1.approxDepth)
    let a ← abstractAtoms pairs a
    let b ← abstractAtoms pairs b
    let pre := mkApp4 (mkConst ``eq_of_check [u]) α instF ρ ρN
    let .forallE _ cz _ _ ← whnfD (← inferType pre) | throwError "linreal: eq_of_check shape"
    let instC ← synthInstance cz
    if linreal.verify.get (← getOptions) then
      let lhs := mkApp5 (mkConst ``E.eval [u]) α instF ρ ρN eA
      let rhs := mkApp5 (mkConst ``E.eval [u]) α instF ρ ρN eB
      unless ← withTransparency .default (isDefEq lhs a <&&> isDefEq rhs b) do
        throwError "linreal: reified sides not defeq"
    -- `eq_of_check {α} [Field α] (ρ) [CharZero α] (a b) (h)`
    mkExpectedTypeHint (mkAppN pre #[instC, eA, eB,
      mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)]) (← mkEq a b)
  closeChecked g ty pf

@[tactic Mathlib.Tactic.Ring.ring1]
def evalRing1LinReal : Tactic := fun stx => do
  unless linreal.get (← getOptions) do throwUnsupportedSyntax
  let red := if stx[1].isNone then TransparencyMode.reducible else .default
  let g ← getMainGoal
  match ← attempt (some g) (do proveEq g red; replaceMainGoal []) with
  | some _ => trace[linreal] "ring1 ok"
  | none =>
    trace[linreal] "ring1 fallback"
    throwUnsupportedSyntax

/-! ## `linarith` / `nlinarith` front end: hypothesis prefilter

Only comparisons over the goal's type that are connected to the goal through shared atoms
(transitively, breadth first, at most `linreal.cap` hypotheses; `linreal.ncap` for `nlinarith`) are
handed to Mathlib's `linarith only`. On failure the stock tactic runs on the whole context. -/

register_option linreal.filter : Bool := {
  defValue := true, descr := "linreal: linarith/nlinarith prefilter hypotheses by atom connectivity to the goal" }
register_option linreal.cap : Nat := { defValue := 40, descr := "linreal: max hypotheses kept for linarith" }
register_option linreal.ncap : Nat := { defValue := 16, descr := "linreal: max hypotheses kept for nlinarith" }

/-- arithmetic atoms of an `α`-term (maximal non-arithmetic subterms; numerals contribute none). -/
partial def atomsOf (e : Expr) (acc : Array Expr) : Array Expr :=
  let e := e.consumeMData
  let add (acc : Array Expr) (x : Expr) := if acc.contains x then acc else acc.push x
  match e.getAppFn with
  | .const c _ =>
    let n := e.getAppNumArgs
    if (c == ``HAdd.hAdd || c == ``HSub.hSub || c == ``HMul.hMul || c == ``HDiv.hDiv) && n == 6 then
      atomsOf (e.getArg! 5) (atomsOf (e.getArg! 4) acc)
    else if (c == ``Neg.neg || c == ``Inv.inv) && n == 3 then atomsOf (e.getArg! 2) acc
    else if c == ``HPow.hPow && n == 6 && (natLit? (e.getArg! 5)).isSome then atomsOf (e.getArg! 4) acc
    else if c == ``OfNat.ofNat && n == 3 then acc
    else if c == ``Nat.cast && n == 3 then atomsOf (e.getArg! 2) acc
    else if e.hasLooseBVars then acc else add acc e
  | _ => if e.hasLooseBVars then acc else add acc e

/-- `(type, atoms)` of a comparison (`<`, `≤`, `=`, `≥`, `>`, `≠`, their negations; `∧` merged). -/
partial def cmpAtoms? (t : Expr) : MetaM (Option (Expr × Array Expr)) := do
  let t ← whnfR (← instantiateMVars t)
  if let some (a, b) := t.and? then
    let some (ty, xs) ← cmpAtoms? a | return none
    let some (ty', ys) ← cmpAtoms? b | return some (ty, xs)
    if ty == ty' then return some (ty, ys.foldl (fun acc y => if acc.contains y then acc else acc.push y) xs)
    return some (ty, xs)
  let t := (t.not?).getD t
  let t := (t.app2? ``Ne).map (fun _ => t) |>.getD t
  match t.getAppFnArgs with
  | (``LT.lt, #[ty, _, a, b]) | (``LE.le, #[ty, _, a, b]) | (``GT.gt, #[ty, _, a, b])
  | (``GE.ge, #[ty, _, a, b]) | (``Eq, #[ty, a, b]) | (``Ne, #[ty, a, b]) =>
    return some (ty, atomsOf b (atomsOf a #[]))
  | _ => return none

/-- coarse connectivity keys of atoms: their free variables (an atom without any is its own key) -/
def coarseKeys (xs : Array Expr) : Array Expr := Id.run do
  let mut out : Array Expr := #[]
  for x in xs do
    let fs := (collectFVars {} x).fvarIds
    if fs.isEmpty then
      unless out.contains x do out := out.push x
    else
      for f in fs do
        unless out.contains (.fvar f) do out := out.push (.fvar f)
  return out

/-- local hypotheses connected to the goal atoms `g0` (breadth first, at most `cap`). -/
def connected (ty : Expr) (g0 : Array Expr) (cap : Nat) (coarse : Bool := false) : MetaM (Array Expr × Nat) := do
  let mut cands : Array (Expr × Array Expr) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if let some (ty', xs) ← cmpAtoms? d.type then
      if ty' == ty then cands := cands.push (d.toExpr, if coarse then coarseKeys xs else xs)
  let g0 := if coarse then coarseKeys g0 else g0
  let total := cands.size
  trace[linreal.debug] m!"GOALATOMS {g0.toList}"
  let mut seen := g0
  let mut kept : Array Expr := #[]
  let mut used := Array.replicate cands.size false
  let mut changed := true
  while changed && kept.size < cap do
    changed := false
    let frontier := seen
    for h : i in [:cands.size] do
      if used[i]! || kept.size ≥ cap then continue
      let (pf, xs) := cands[i]
      if xs.isEmpty || xs.any frontier.contains then
        kept := kept.push pf; used := used.set! i true; changed := true
        for x in xs do
          unless seen.contains x do seen := seen.push x
  return (kept, total)

/-! ### the reflective `linarith` -/

register_option linreal.cert : Bool := {
  defValue := true, descr := "linreal: linarith over ordered fields by one reflective certificate (`LinReal.unsat`)" }

partial def toExprInt (i : Int) : Expr :=
  if i ≥ 0 then mkApp (mkConst ``Int.ofNat) (mkRawNatLit i.toNat)
  else mkApp (mkConst ``Int.negSucc) (mkRawNatLit (-i - 1).toNat)

def relExpr : Rel → Expr
  | .lt => mkConst ``Rel.lt | .le => mkConst ``Rel.le | .eq => mkConst ``Rel.eq

/-- comparison facts over `α` from a proof (splitting `∧`, turning `¬ a < b` into `b ≤ a`). -/
partial def factsOf (α : Expr) (pf : Expr) (depth : Nat := 0) : MetaM (Array (Rel × Expr × Expr × Expr)) := do
  if depth > 8 then return #[]
  let t ← whnfR (← instantiateMVars (← inferType pf))
  if let some (_, _) := t.and? then
    return (← factsOf α (← mkAppM ``And.left #[pf]) (depth+1)) ++ (← factsOf α (← mkAppM ``And.right #[pf]) (depth+1))
  if let some t' := t.not? then
    let t' ← whnfR t'
    match t'.getAppFnArgs with
    | (``LT.lt, #[ty, _, a, b]) => if ty == α then return #[(.le, b, a, ← mkAppM ``le_of_not_gt #[pf])] else return #[]
    | (``LE.le, #[ty, _, a, b]) => if ty == α then return #[(.lt, b, a, ← mkAppM ``lt_of_not_ge #[pf])] else return #[]
    | _ => return #[]
  if !(α.isConstOf ``Nat) then
    match t.getAppFnArgs with
    | (``LT.lt, #[ty, _, _, _]) | (``LE.le, #[ty, _, _, _]) | (``Eq, #[ty, _, _]) =>
      if ty.isConstOf ``Nat then
        let nm := match t.getAppFn.constName! with
          | ``LT.lt => ``natLt | ``LE.le => ``natLe | _ => ``natEq
        let some pf' ← observing? (mkAppOptM nm #[α, none, none, none, none, none, pf]) | return #[]
        return ← factsOf α pf' (depth + 1)
    | _ => pure ()
  match t.getAppFnArgs with
  | (``LT.lt, #[ty, _, a, b]) => if ty == α then return #[(.lt, a, b, pf)] else return #[]
  | (``LE.le, #[ty, _, a, b]) => if ty == α then return #[(.le, a, b, pf)] else return #[]
  | (``Eq, #[ty, a, b]) => if ty == α then return #[(.eq, a, b, pf)] else return #[]
  | _ => return #[]

/-- `Poly` → linarith `Linexp` (descending variable index), monomials interned in `mm`; scaled to
integer coefficients by the returned factor. -/
def toLinexp (p : Poly) (mm : Std.HashMap Mon Nat) : (Linarith.Linexp × Nat × Std.HashMap Mon Nat) := Id.run do
  let L : Nat := p.foldl (fun (l : Nat) (x : Mon × ℚ) => Nat.lcm l x.2.den) 1
  let mut mm := mm
  let mut out : Array (Nat × Int) := #[]
  for (m, c) in p do
    let i ← match mm[m]? with
      | some i => pure i
      | none => do let i := mm.size; mm := mm.insert m i; pure i
    out := out.push (i, (c * (L : ℚ)).num)
  return ((out.qsort (fun x y => x.1 > y.1)).toList, L, mm)

/-- `ℕ`-cast subterms reachable through `+ * - neg` (as `Linarith.getNatComparisons`) -/
partial def natCasts (e : Expr) (acc : Array Expr) : Array Expr :=
  match e.getAppFnArgs with
  | (``Nat.cast, #[_, _, n]) => if acc.contains n then acc else acc.push n
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``HMul.hMul, #[_, _, _, _, a, b])
  | (``HSub.hSub, #[_, _, _, _, a, b]) => natCasts b (natCasts a acc)
  | (``Neg.neg, #[_, _, a]) => natCasts a acc
  | _ => acc

/-- square subterms `x ^ 2`, `x * x` of an `α`-term -/
partial def squares (α : Expr) (e : Expr) (acc : Array (Expr × Bool)) : Array (Expr × Bool) :=
  let e := e.consumeMData
  let acc := match e.getAppFnArgs with
    | (``HPow.hPow, #[t, _, _, _, x, k]) =>
      if t == α && natLit? k == some 2 && !x.hasLooseBVars && !acc.contains (x, true) then acc.push (x, true) else acc
    | (``HMul.hMul, #[t, _, _, _, x, y]) =>
      if t == α && x == y && !x.hasLooseBVars && !acc.contains (x, false) then acc.push (x, false) else acc
    | _ => acc
  match e with
  | .app f a => squares α a (squares α f acc)
  | _ => acc

/-- nlinarith's extra facts: squares of square subterms, and pairwise products of the facts in
`t R 0` form -/
def nlExtras (α : Expr) (facts : Array (Rel × Expr × Expr × Expr)) : MetaM (Array Expr) := do
  let mut sq : Array (Expr × Bool) := #[]
  for (_, a, b, _) in facts do sq := squares α b (squares α a sq)
  let mut base : Array (Rel × Expr) := #[]
  for (x, isSq) in sq do
    let some pf ← observing? (mkAppM (if isSq then ``sq_nonneg else ``mul_self_nonneg) #[x]) | continue
    base := base.push (.le, ← mkAppM ``Linarith.sub_nonpos_of_le #[pf])
  for (r, _, _, pf) in facts do
    let some z ← observing? (match r with
      | .lt => mkAppM ``Linarith.sub_neg_of_lt #[pf]
      | .le => mkAppM ``Linarith.sub_nonpos_of_le #[pf]
      | .eq => mkAppM ``sub_eq_zero_of_eq #[pf]) | continue
    base := base.push (r, z)
  let mut out : Array Expr := #[]
  for h : i in [:base.size] do
    for h' : j in [i:base.size] do
      let (ri, zi) := base[i]
      let (rj, zj) := base[j]
      let pr ← observing? (match ri, rj with
        | .eq, _ => mkAppM ``Linarith.zero_mul_eq #[zi, zj]
        | _, .eq => mkAppM ``Linarith.mul_zero_eq #[zi, zj]
        | .lt, .lt => mkAppM ``mul_pos_of_neg_of_neg #[zi, zj]
        | .lt, .le => do mkAppM ``mul_nonneg_of_nonpos_of_nonpos #[← mkAppM ``le_of_lt #[zi], zj]
        | .le, .lt => do mkAppM ``mul_nonneg_of_nonpos_of_nonpos #[zi, ← mkAppM ``le_of_lt #[zj]]
        | .le, .le => mkAppM ``mul_nonneg_of_nonpos_of_nonpos #[zi, zj])
      if let some pr := pr then out := out.push pr
  -- the square facts themselves
  for (x, isSq) in sq do
    if let some pf ← observing? (mkAppM (if isSq then ``sq_nonneg else ``mul_self_nonneg) #[x]) then
      out := out.push pf
  return out

/-- prove `False` from the proofs `hyps` (comparisons over the ordered field `α`) by one `unsat`. -/
def certFalse (α : Expr) (hyps : Array Expr) (red : TransparencyMode) (nl : Bool := false) : MetaM Expr := do
  let u ← getDecLevel α
  let instF ← synthInstance (mkApp (mkConst ``Field [u]) α)
  let instL ← synthInstance (mkApp (mkConst ``LinearOrder [u]) α)
  let pre0 := mkApp3 (mkConst ``unsat [u]) α instF instL
  let .forallE _ tyS _ _ ← whnfD (← inferType pre0) | throwError "linreal: unsat shape"
  let instS ← synthInstance tyS
  let mut facts : Array (Rel × Expr × Expr × Expr) := #[]
  for h in hyps do facts := facts ++ (← factsOf α h)
  -- as linarith's `natToInt`: `0 ≤ ↑n` for the `ℕ`-casts in the facts
  let mut casts : Array Expr := #[]
  for (_, a, b, _) in facts do casts := natCasts b (natCasts a casts)
  for n in casts do
    if let some pf ← observing? (mkAppM ``Linarith.natCast_nonneg #[α, n]) then
      facts := facts ++ (← factsOf α pf)
  if nl then
    for pf in ← nlExtras α facts do facts := facts ++ (← factsOf α pf)
  let (rs, atoms) ← AtomM.run red do
    let mut rs : Array (F × Expr) := #[]
    for (r, a, b, pf) in facts do
      rs := rs.push (⟨r, ← reify α a, ← reify α b⟩, pf)
    -- `0 ≤ ↑x` for every `ℕ`-atom
    let atoms0 := (← get).atoms
    for x in atoms0 do
      if (← instantiateMVars (← inferType x)).isConstOf ``Nat then
        if let some pf ← (observing? (mkAppOptM ``natNonneg #[α, none, none, none, x]) : MetaM _) then
          let (i, _) ← AtomM.addAtom x
          rs := rs.push (⟨.le, .zero, .ncast (.atom i)⟩, pf)
    return (rs, (← get).atoms)
  -- comps
  let mut mm : Std.HashMap Mon Nat := {}
  mm := mm.insert [] 0
  let mut comps : Array Linarith.Comp := #[⟨Mathlib.Ineq.lt, [(0, -1)]⟩]
  let mut owner : Array (Nat × Int) := #[(0, 0)]   -- comp → (fact index, multiplier per unit)
  for h : i in [:rs.size] do
    let (f, _) := rs[i]
    let some p := (E.sub f.a f.b).norm | continue
    let (le, L, mm') := toLinexp p mm
    mm := mm'
    let str := match f.r with | .lt => Mathlib.Ineq.lt | .le => Mathlib.Ineq.le | .eq => Mathlib.Ineq.eq
    comps := comps.push ⟨str, le⟩; owner := owner.push (i, L)
    if f.r == .eq then
      comps := comps.push ⟨Mathlib.Ineq.eq, le.map fun (j, c) => (j, -c)⟩; owner := owner.push (i, -(L : Int))
  let cert ← try Linarith.CertificateOracle.simplexAlgorithmSparse.produceCertificate comps.toList (mm.size - 1)
    catch e =>
      trace[linreal.debug] m!"oracle failed on {rs.size} facts, atoms {atoms.toList}"
      throw e
  let mut coef : Array Int := Array.replicate rs.size 0
  for (j, c) in cert.toList do
    if j == 0 || j ≥ owner.size then continue
    let (i, m) := owner[j]!
    coef := coef.modify i (· + m * c)
  -- keep the facts with nonzero multipliers
  let mut used : Array (F × Expr) := #[]
  let mut cs : Array Int := #[]
  for h : i in [:rs.size] do
    if coef[i]! != 0 then used := used.push rs[i]; cs := cs.push coef[i]!
  let fs := used.map (·.1)
  unless checkU fs.toList cs.toList do throwError "linreal: certificate check failed"
  let fE := mkConst ``F
  let fsE ← mkListLit fE (fs.toList.map fun f => mkApp3 (mkConst ``F.mk) (relExpr f.r) (toExprE f.a) (toExprE f.b))
  let csE ← mkListLit (mkConst ``Int) (cs.toList.map toExprInt)
  let verify := linreal.verify.get (← getOptions)
  let prfs := used.map (·.2)
  let factTys ← prfs.mapM fun p => do instantiateMVars (← inferType p)
  withGenAtoms atoms prfs factTys (mkConst ``False) fun zs hs => do
    let (ρ, ρN) ← mkCtx α zs
    -- `All ρ fs` as nested `And.intro`
    let mut allPf := mkConst ``True.intro
    for i in (List.range used.size).reverse do
      let f := used[i]!.1
      let pf := hs[i]!
      let ty ← inferType pf
      if verify then
        let holds := mkApp6 (mkConst ``F.holds [u]) α instF instL ρ ρN
          (mkApp3 (mkConst ``F.mk) (relExpr f.r) (toExprE f.a) (toExprE f.b))
        unless ← withTransparency .default (isDefEq holds ty) do
          trace[linreal.debug] m!"fact not defeq: {ty}\n  vs {← whnfD holds}"
          throwError "linreal: fact not defeq"
      allPf := mkApp4 (mkConst ``And.intro) ty (← whnfR (← inferType allPf)) pf allPf
    return mkAppN pre0 #[instS, ρ, ρN, fsE, csE, allPf,
      mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)]

/-- the goal type over which to certify -/
def goalField? (t : Expr) : MetaM (Option Expr) := do
  let t ← whnfR t
  let t := (t.not?).getD t
  let t ← whnfR t
  match t.getAppFnArgs with
  | (``LT.lt, #[ty, _, _, _]) | (``LE.le, #[ty, _, _, _]) | (``Eq, #[ty, _, _]) => return some ty
  | _ => return none

/-- close `g` (a comparison over an ordered field) from `hyps` by reflective certificates. -/
partial def certGoal (g : MVarId) (hyps : Array Expr) (red : TransparencyMode) (nl : Bool := false) :
    MetaM Unit := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let some α0 ← goalField? t | do
    -- `False` (or another goal: exfalso): try the ordered-field types of the hypotheses
    let g' ← if (← whnfR t).isFalse then pure g else g.exfalso
    let mut tys : Array Expr := #[]
    for h in hyps do
      if let some ty ← goalField? (← inferType h) then
        let ty := if ty.isConstOf ``Nat then mkConst ``Rat else ty
        unless tys.contains ty do tys := tys.push ty
    for ty in tys do
      if let some pf ← observing? (certFalse ty hyps red nl) then
        closeChecked g' (← instantiateMVars (← g'.getType)) pf; return
    throwError "linreal: no type works"
  let α := if α0.isConstOf ``Nat then mkConst ``Rat else α0
  if (← whnfR t).isEq then
    let [g₁, g₂] ← g.apply (← mkConstWithFreshMVarLevels ``Linarith.eq_of_not_lt_of_not_gt) | throwError "linreal: eq split"
    certGoal g₁ hyps red nl; certGoal g₂ hyps red nl
    return
  let (some (_, nv), g') ← Linarith.applyContrLemma g | throwError "linreal: no contr lemma"
  g'.withContext do
    let pf ← certFalse α (hyps.push nv) red nl
    closeChecked g' (← instantiateMVars (← g'.getType)) pf


def runFiltered (nl : Bool) (args : Array Syntax) (cfg : Linarith.LinarithConfig) (only : Bool := false) :
    TacticM Bool := do
  let g ← getMainGoal
  g.withContext do
    let t ← whnfR (← instantiateMVars (← g.getType))
    if t.and?.isSome then return false
    let (ty?, g0) ← match ← cmpAtoms? t with
      | some (ty, g0) => pure (some ty, g0)
      | none => pure (none, #[])
    let opts ← getOptions
    let cap := if nl then linreal.ncap.get opts else linreal.cap.get opts
    let extra ← args.mapM fun a => elabTermWithoutNewMVars `linarith ⟨a⟩
    -- the extra terms' atoms join the seed
    let mut g0 := g0
    for e in extra do
      if let some (_, xs) ← cmpAtoms? (← inferType e) then
        for x in xs do unless g0.contains x do g0 := g0.push x
    let (kept, total) ← match ty? with
      | some ty => connected ty g0 cap
      | none => do
        -- `False` goal: all comparisons (no filter)
        let mut hs : Array Expr := #[]
        for d in ← getLCtx do
          if !d.isImplementationDetail && (← cmpAtoms? d.type).isSome then hs := hs.push d.toExpr
        pure (hs, hs.size)
    let cfg := if nl then { cfg with preprocessors := cfg.preprocessors.concat Linarith.nlinarithExtras } else cfg
    let s ← saveState
    let nm := if nl then "nlinarith" else "linarith"
    let tryCert (hs : Array Expr) (stage : String) : TacticM Bool := do
      let g ← getMainGoal
      match ← attempt (some g) (do certGoal g hs cfg.transparency nl; replaceMainGoal [])
          (linreal.certcap.get opts) with
      | some _ =>
        trace[linreal] m!"{nm} cert{stage} ok kept {hs.size - extra.size}/{total}"
        return true
      | none =>
        trace[linreal] m!"{nm} cert{stage} FAIL kept {hs.size - extra.size}/{total}"
        s.restore
        return false
    let mut kept := kept
    if linreal.cert.get opts then
      if only then return ← tryCert extra ""
      if ← tryCert (kept ++ extra) "" then return true
      -- second stage: coarse (free-variable) connectivity, larger cap (for nlinarith only with
      -- `linreal.nlretry`: its products make the wider oracle call cost seconds before the fallback)
      if kept.size < total && (!nl || linreal.nlretry.get opts) then
        if let some ty := ty? then
          let (kept2, _) ← connected ty g0 (2 * cap) (coarse := true)
          if kept2.size > kept.size then
            kept := kept2
            if ← tryCert (kept ++ extra) "2" then return true
    if only then return false
    if kept.size == total then return false   -- nothing filtered: let the stock tactic run
    let g ← getMainGoal
    match ← attempt (some g) (liftMetaFinishingTactic <| Linarith.linarith true (kept ++ extra).toList cfg) with
    | some _ =>
      trace[linreal] m!"{nm} filtered ok kept {kept.size}/{total}"
      return true
    | none =>
      trace[linreal] m!"{nm} filtered FAIL kept {kept.size}/{total}"
      s.restore
      return false

def frontEnd (nl : Bool) (stx : Syntax) : TacticM Unit := do
  unless linreal.get (← getOptions) && linreal.filter.get (← getOptions) do throwUnsupportedSyntax
  -- `linarith !? cfg only? [args]?`
  let bang := !stx[1].isNone
  let rest := stx[2]
  let cfgStx := rest[0]
  let only := !rest[1].isNone
  let args : Array Syntax := if rest[2].isNone then #[] else rest[2][1].getSepArgs
  if (← instantiateMVars (← getMainTarget)).hasExprMVar then throwUnsupportedSyntax
  let g ← getMainGoal
  let hb0 ← IO.getNumHeartbeats
  let ok ← attempt (some g) (withMainContext do
    let cfg := (← Mathlib.Tactic.elabLinarithConfig cfgStx).updateReducibility bang
    runFiltered nl args cfg only)
  unless ok == some true do
    -- no certificate: the stock tactic gets the heartbeats the failed stages used
    IO.setNumHeartbeats hb0
    withOptions (linreal.filter.set · false) (evalTactic stx)


@[tactic Mathlib.Tactic.linarith] def evalLinarithLR : Tactic := frontEnd false
@[tactic Mathlib.Tactic.nlinarith] def evalNlinarithLR : Tactic := frontEnd true

end LinReal

end
end
