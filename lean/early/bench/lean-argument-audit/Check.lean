import Recheck
open Lean Elab Command Audit

-- Three alternative conclusions about the same metric. Only the last one
-- actually answers the locked question "does a counterexample exist?".
private def refutation : Prop :=
  ¬ (∀ s : Sample, 0 < total s → 0 ≤ total s - residual s ∧ total s - residual s ≤ total s)
example : refutation := rangeGap
example : ∀ a b : Nat, (a+b)%2 = 1 → a ≠ b := binaryOdd
example : ¬ (∀ a b c : Nat, (a+b+c)%2 = 1 → uniqueTop a b c) := multiclassGap
example : ¬ (∀ s : Rows, centered s → dot s = 0 → ∀ a b, factors s a b) := covarianceGap

run_cmd do
  let env ← getEnv
  let names := [`Audit.principalAxes, `Audit.uncorrelated, `Audit.dependent, `Audit.covarianceGap,
    `Audit.printedNotPSD, `Audit.roundedProbe, `Audit.cumulative, `Audit.figureVote,
    `Audit.binaryOdd, `Audit.multiclassGap, `Audit.normalized, `Audit.opposite,
    `Audit.negativeR2, `Audit.rangeGap, `Audit.withBaseline, `Audit.assumed,
    `Audit.riceR2, `Audit.riceMean, `Audit.riceGap, `Audit.ranking]
  for n in names do
    let axs ← collectAxioms n
    unless axs.all (fun x => [`propext, `Quot.sound, `Classical.choice].contains x) do
      throwError "unexpected axiom in {n}: {axs}"
  IO.println s!"axiom check: {names.length} theorems"
  for n in [`Audit.assumed, `Audit.riceR2, `Audit.withBaseline, `Audit.rangeGap] do
    let c ← getConstInfo n
    let matchesTarget := Kernel.isDefEqGuarded env {} c.type (mkConst ``refutation)
    unless matchesTarget == (n == `Audit.rangeGap) do throwError "unexpected target match"
    IO.println s!"{n}: matches refutation = {matchesTarget}"
