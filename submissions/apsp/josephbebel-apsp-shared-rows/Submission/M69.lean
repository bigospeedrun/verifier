module

public meta import Lean.Elab.Tactic.Omega
public meta import Lean.Meta.Tactic.Clear
set_option autoImplicit true
set_option maxHeartbeats 800000


section


/-!
# `omega` over the small facts (`ModLibRamOmega`)

In a long RAM proof the local context holds hundreds of facts, some of them large: budget and
region inequalities with long sums of opaque terms.  `omega` turns every arithmetic fact into
constraints over all atoms, so each call pays for the large facts even when it does not use them.
On `ModSr2LayVisKindProjRamFrTop` that work is 19 GB of anonymous memory.

`ram_omega` first runs `omega` with every hypothesis larger than `ram_omega.threshold` expression
nodes cleared.  If that fails, it runs plain `omega`, so it never proves less than `omega`.

Header rollout, as with ShrinkTac: with `set_option ram_omega.all true`, plain `omega` takes the
same route.  Both options default off, so importing this module changes nothing by itself.

    import ModLibRamOmega
    set_option ram_omega.all true          -- every `omega` clears large facts first
    set_option ram_omega.threshold 200     -- (default) node count above which a fact is cleared
    set_option trace.ram_omega true        -- one line per call: `fired` (cleared run closed it) or `fallback`
-/

public meta section

namespace RamLib

open Lean Meta Elab Tactic

register_option ram_omega.all : Bool :=
  { defValue := false, descr := "plain `omega` first runs with large hypotheses cleared (as `ram_omega`)" }
register_option ram_omega.threshold : Nat :=
  { defValue := 200, descr := "`ram_omega`: hypotheses whose statement has more expression nodes than this are cleared" }

initialize registerTraceClass `ram_omega

/-- Does the expression have more than `n` nodes (counted without sharing, stopping early)? -/
def exprLarger (e : Lean.Expr) (n : Nat) : Bool :=
  go e 0 > n
where
  go (e : Lean.Expr) (k : Nat) : Nat :=
    if k > n then k else
    match e with
    | .app f a => go a (go f (k + 1))
    | .lam _ t b _ | .forallE _ t b _ => go b (go t (k + 1))
    | .letE _ t v b _ => go b (go v (go t (k + 1)))
    | .mdata _ b | .proj _ _ b => go b (k + 1)
    | _ => k + 1

/-- Run `omega` (the syntax `stx`, with `ram_omega.all` off) on the main goal with the large
propositional hypotheses cleared; if that fails, on the original goal. -/
def omegaSmall (stx : Syntax) : TacticM Unit := do
  let lim := ram_omega.threshold.get (← getOptions)
  let off : TacticM Unit → TacticM Unit := withOptions (ram_omega.all.set · false)
  let g ← getMainGoal
  let s ← saveState
  let (cleared, k) ← g.withContext do
    let mut drop : Array FVarId := #[]
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      if exprLarger t lim then
        if (← isProp t) then drop := drop.push d.fvarId
    let g' ← g.tryClearMany drop
    return (g', drop.size)
  if k == 0 then off (evalTactic stx); return
  try
    setGoals [cleared]
    off (evalTactic stx)
    trace[ram_omega] "fired (cleared {k})"
  catch _ =>
    s.restore
    trace[ram_omega] "fallback (cleared {k})"
    off (evalTactic stx)

/-- `omega` after clearing every hypothesis larger than `ram_omega.threshold` nodes; plain `omega`
if that fails. -/
elab tk:"ram_omega" : tactic => withRef tk do omegaSmall (← `(tactic| omega))

/-- The header switch: with `ram_omega.all`, `omega` runs as `ram_omega`. -/
@[tactic Lean.Parser.Tactic.omega] def evalOmegaSmall : Tactic := fun stx => do
  unless ram_omega.all.get (← getOptions) do throwUnsupportedSyntax
  omegaSmall stx

end RamLib

end

end
