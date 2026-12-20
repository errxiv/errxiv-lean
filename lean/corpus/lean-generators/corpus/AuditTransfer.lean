import ReverseTV
import Controls
import Lean

open Lean Elab Command

-- Fail if an audited proposition no longer uses the claimed proof, or adds an axiom.
run_cmd do
  let links := [
    (`Controls.basis_pursuit, [`Recovery.weighted]),
    (`Controls.pointwise, []),
    (`Controls.zero_fails, []),
    (`Recovery.recovery_iff, [`Recovery.necessary, `Recovery.sufficient]),
    (`Recovery.weighted, [`Recovery.recovery_iff]),
    (`Recovery.multiple, [`Recovery.recovery_iff]),
    (`Variation.exact_iff_gap, [`Recovery.weighted, `Recovery.nsp_iff_belowHalf,
      `Variation.convert_support, `Variation.convert_mass, `Variation.convert_total]),
    (`Variation.lemma_3_1, [`Variation.exact_iff_gap]),
    (`Variation.constants_matter, []),
    (`ReverseTV.fromTV, [`ReverseTV.objective, `ReverseTV.kernel]),
    (`ReverseTV.matched, [`ReverseTV.fromTV, `ReverseTV.objective, `ReverseTV.kernel])]
  for (name, parents) in links do
    let some (.thmInfo info) := (← getEnv).find? name | throwError "missing {name}"
    let axs ← collectAxioms name
    unless axs.all (fun a => [`propext, `Quot.sound, `Classical.choice].contains a) do
      throwError "unexpected axioms for {name}: {axs}"
    let deps := info.value.getUsedConstants
    for parent in parents do
      unless deps.contains parent do throwError "missing direct dependency {name} -> {parent}"
      IO.println s!"EDGE {name} {parent}"
    IO.println s!"CHECKED {name}"
