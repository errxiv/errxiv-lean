import BlockLink
import BlockProof
import CRT
import Capacity
import CoherenceEdge
import ConstantsCRT
import DualRepair
import GaugeTransfer
import GreedyCriteria
import GreedyPath
import HardProjection
import Hoeffding
import JointSupport
import MedianForward
import MixRecover
import Mixing
import NeighborBridge
import NullRisk
import RangeReturn
import SparkLink
open Lean Elab Command Meta
set_option format.width 155
run_cmd do
  for name in [`BlockLink.enough,`BlockProof.gapRule,`Capacity.halfRule,`Capacity.unitRule,`CohEdge.threshold,`DualRepair.exactBound,`DualRepair.paper,`GaugeLaw.budget,`GaugeLaw.force,`Greedy.paper,`Greedy.path,`Greedy.step,`HardProjection.criterion,`HardProjection.optimum,`JointSupport.readback,`JointSupport.supportPort,`MedianBound.common,`Mixing.common,`Mixing.preserve,`Mixing.recover,`NeighborMass.common,`Noisy.numeric,`Noisy.theorem12,`NullRisk.common,`NullRisk.worst,`RangeCert.allSigns,`TensorTail.symmetricWidth,`TensorTail.thresholds,`WeakSpark.toSparsest] do
    let some (.thmInfo info) := (← getEnv).find? name | throwError "expected theorem {name}"
    let ax ← collectAxioms name
    unless ax.all (fun n => [`propext,`Classical.choice,`Quot.sound].contains n) do throwError "bad axioms {name} {ax}"
    let fmt ← liftTermElabM do Meta.ppExpr info.type
    IO.println s!"BEGIN {name}"
    IO.println fmt.pretty
    IO.println "END"
