import BernsteinDisk
import Blocks
import Calculus
import CircleSharp
import Connect
import Demix
import Descent
import Diagonal
import Elastic
import Extend
import Fejer
import FuseRule
import Fused
import Hilbert
import Isometry
import Lifting
import Links
import NetBoth
import OnePoint
import PLink
import PNorm
import ProjectionBound
import Proximal
import Regression
import RowDisk
import Shared
import ShiftPanel
import SlopeBound
import Smooth
import SmoothLink
import Spectral
import Threshold
open Lean Elab Command Meta
set_option format.width 155
run_cmd do
  for name in [`Allocation.division,`Atlas.independent,`Atlas.kernel,`Atlas.mass,`Atlas.recovery,`Blocks.spark,`Bridge.fixed,`Bridge.forwardBackward,`Bridge.nesting,`Bridge.prox,`Bridge.scale,`CalcProx.change,`CalcProx.quadratic,`CalcProx.reflect,`CalcProx.scale,`CalcProx.shift,`CircleGrid.disk,`CircleGrid.sharp,`CircleGrid.supremum,`Demix.disjoint,`Demix.intersection,`Descent.disjoint_unit,`Elastic.coord,`Elastic.kkt,`Fused.formula,`Fused.lemmaA1,`Fused.unique,`Hard.optimalFactor,`Hard.recovery,`Isometry.coherence_bound,`Isometry.monotone_constant,`Lift.identity,`Nets.both,`Nets.large,`OnePoint.kernel,`Orders.failureOne,`Orders.halfFirst,`Orders.halfSecond,`Orders.printed,`ProjectionBound.lower,`ProjectionBound.strong,`Proximal.basis,`Proximal.scalar,`Proximal.shrinks,`RealSpace.maximal,`RealSpace.reflect,`RealSpace.resolvent,`RestrictedGram.transport,`RowDisk.common,`ShiftPanel.common,`SlopeBound.coco,`SlopeBound.descent,`SlopeBound.dualFirm,`SlopeBound.weak,`SmallP.corollary,`SmallP.normRule,`SmallP.nullClassification,`Smooth.fixed,`Smooth.stationarity,`SparseQP.objective,`Split.finite] do
    let some (.thmInfo info) := (← getEnv).find? name | throwError "expected theorem {name}"
    let ax ← collectAxioms name
    unless ax.all (fun n => [`propext,`Classical.choice,`Quot.sound].contains n) do throwError "bad axioms {name} {ax}"
    let fmt ← liftTermElabM do Meta.ppExpr info.type
    IO.println s!"BEGIN {name}"
    IO.println fmt.pretty
    IO.println "END"
