import ColumnBound
import KroneckerCoh
import MergeSupport
import PolarRows
import RankDual
import ShrinkMatrix
open Lean Elab Command Meta
set_option format.width 155
run_cmd do
  for name in [`ColumnBound.bound,`ColumnBound.common,`ColumnBound.radial,`KroneckerCoh.maximum,`KroneckerCoh.normalized,`MergeSupport.common,`MergeSupport.sufficient,`PolarRows.normalize,`PolarRows.polar,`PolarRows.unique,`SpectralFit.optimum,`SpectralFit.ordered,`Truncation.paired] do
    let some (.thmInfo info) := (← getEnv).find? name | throwError "expected theorem {name}"
    let ax ← collectAxioms name
    unless ax.all (fun n => [`propext,`Classical.choice,`Quot.sound].contains n) do throwError "bad axioms {name} {ax}"
    let fmt ← liftTermElabM do Meta.ppExpr info.type
    IO.println s!"BEGIN {name}"
    IO.println fmt.pretty
    IO.println "END"
