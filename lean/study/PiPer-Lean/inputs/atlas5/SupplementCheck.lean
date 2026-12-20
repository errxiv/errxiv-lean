import FourRows
import PairScale
import BellMass
import BellDeriv
import CrossGram
import StageChoice
open Lean Elab Command
run_cmd do
  for name in [`FourRows.iid,`FourRows.small,`FourRows.fixed,`FourRows.simultaneous,`FourRows.size,`FourRows.counter,`FourRows.source,`FourRows.impossible,`PairScale.sharp,`PairScale.equal,`PairScale.normalized,`PairScale.angle,`PairScale.facts,`PairScale.distances,`PairScale.gap,`PairScale.cosine,`PairScale.ends,`PairScale.explicit,`PairScale.family,`BellMass.continuous_g,`BellMass.integ,`BellMass.dg,`BellMass.dG,`BellMass.pos,`BellMass.decreasing,`BellMass.tangent,`BellMass.root,`BellMass.minimum,`BellMass.quotient,`BellMass.firstD,`BellMass.secondD,`BellMass.thirdD,`BellMass.mismatch,`BellMass.corrected,`CrossGram.equivalent,`CrossGram.infer,`CrossGram.common,`StageChoice.common,`StageChoice.criterion,`StageChoice.leastNecessary,`StageChoice.failure,`StageChoice.atMostOne] do
    let some (.thmInfo _) := (← getEnv).find? name | throwError "not a theorem {name}"
    let ax ← collectAxioms name
    unless ax.all (fun a => [`propext,`Classical.choice,`Quot.sound].contains a) do
      throwError "unexpected axioms {name} {ax}"
    IO.println s!"VALID {name}"
