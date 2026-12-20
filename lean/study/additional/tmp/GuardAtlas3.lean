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
import Lean
open Lean Meta Elab Command
namespace SignatureGuard

def renameTop : Expr → Expr
  | .forallE _ d b bi => .forallE (Name.mkSimple "renamed") d (renameTop b) bi
  | e => e

def inspect (n : Name) (origin : Expr) (tag : String) (candidate : Expr) : MetaM Unit := do
  if candidate.hasFVar || candidate.hasLooseBVars || candidate.hasMVar then
    throwError "open test case {n} {tag}"
  check candidate
  unless ← isProp candidate do throwError "not a proposition"
  let eq ← isDefEq origin candidate
  let doc ← ppExpr candidate
  IO.println s!"CASE {n} {tag} {eq}"
  IO.println doc.pretty
  IO.println "DONE"

def compare (name : Name) : MetaM Unit := do
  let info ← getConstInfo name
  let src := info.type
  let emit := inspect name src
  emit "rename" (renameTop src)
  emit "identity" (← mkAppM (Name.mkSimple "id") #[src])
  emit "trueConj" (mkAnd src (mkConst (Name.mkSimple "True")))
  forallTelescope src fun xs body => do
    emit "denyConclusion" (← mkForallFVars xs (mkNot body))
    for j in [:xs.size] do
      let i := xs.size - 1 - j
      let ty ← inferType xs[i]!
      if ← isProp ty then
        let t ← mkForallFVars (xs.eraseIdx! i) body
        if !t.hasFVar then
          emit "dropPremise" t
          let neg ← mkArrow (mkNot ty) body
          let inv ← mkArrow body ty
          emit "negatePremise" (← mkForallFVars (xs.eraseIdx! i) neg)
          emit "reversePremise" (← mkForallFVars (xs.eraseIdx! i) inv)
          break
    if body.isAppOfArity (Name.mkSimple "Iff") 2 then
      let u := body.appFn!.appArg!
      let v := body.appArg!
      emit "forwardOnly" (← mkForallFVars xs (← mkArrow u v))
      emit "flipIff" (← mkForallFVars xs (mkApp2 body.appFn!.appFn! v u))
    let mut done := false
    for x in xs do
      if done then break
      let tx ← inferType x
      if ← isProp tx then continue
      for y in xs do
        if x == y then continue
        let ty ← inferType y
        unless ← isDefEq tx ty do continue
        let alt := body.replaceFVars #[x,y] #[y,x]
        if alt == body then continue
        let t ← mkForallFVars xs alt
        try
          check t
        catch _ =>
          continue
        emit "swapConclusionArguments" t
        done := true
        break
    let changed ← IO.mkRef false
    let alt ← Meta.transform src (pre := fun e => do
      if ← changed.get then return .done e
      let f := e.getAppFn
      let isLe := f.isConstOf (Name.str (Name.mkSimple "LE") "le")
      let isLt := f.isConstOf (Name.str (Name.mkSimple "LT") "lt")
      if (isLe || isLt) && e.getAppNumArgs == 4 then
        let target := if isLe then Name.str (Name.mkSimple "LT") "lt" else Name.str (Name.mkSimple "LE") "le"
        try
          let newExpr ← mkAppM target #[e.appFn!.appArg!,e.appArg!]
          let newExpr ← instantiateMVars newExpr
          if !newExpr.hasMVar then
            changed.set true
            return .done newExpr
        catch _ =>
          return .continue
      return .continue)
    if ← changed.get then emit "strictBoundary" alt
end SignatureGuard


set_option maxHeartbeats 2400000
run_cmd liftTermElabM do SignatureGuard.compare `BlockLink.enough
run_cmd liftTermElabM do SignatureGuard.compare `BlockProof.gapRule
run_cmd liftTermElabM do SignatureGuard.compare `Capacity.halfRule
run_cmd liftTermElabM do SignatureGuard.compare `Capacity.unitRule
run_cmd liftTermElabM do SignatureGuard.compare `CohEdge.threshold
run_cmd liftTermElabM do SignatureGuard.compare `DualRepair.exactBound
run_cmd liftTermElabM do SignatureGuard.compare `DualRepair.paper
run_cmd liftTermElabM do SignatureGuard.compare `GaugeLaw.budget
run_cmd liftTermElabM do SignatureGuard.compare `GaugeLaw.force
run_cmd liftTermElabM do SignatureGuard.compare `Greedy.paper
run_cmd liftTermElabM do SignatureGuard.compare `Greedy.path
run_cmd liftTermElabM do SignatureGuard.compare `Greedy.step
run_cmd liftTermElabM do SignatureGuard.compare `HardProjection.criterion
run_cmd liftTermElabM do SignatureGuard.compare `HardProjection.optimum
run_cmd liftTermElabM do SignatureGuard.compare `JointSupport.readback
run_cmd liftTermElabM do SignatureGuard.compare `JointSupport.supportPort
run_cmd liftTermElabM do SignatureGuard.compare `MedianBound.common
run_cmd liftTermElabM do SignatureGuard.compare `Mixing.common
run_cmd liftTermElabM do SignatureGuard.compare `Mixing.preserve
run_cmd liftTermElabM do SignatureGuard.compare `Mixing.recover
run_cmd liftTermElabM do SignatureGuard.compare `NeighborMass.common
run_cmd liftTermElabM do SignatureGuard.compare `Noisy.numeric
run_cmd liftTermElabM do SignatureGuard.compare `Noisy.theorem12
run_cmd liftTermElabM do SignatureGuard.compare `NullRisk.common
run_cmd liftTermElabM do SignatureGuard.compare `NullRisk.worst
run_cmd liftTermElabM do SignatureGuard.compare `RangeCert.allSigns
run_cmd liftTermElabM do SignatureGuard.compare `TensorTail.symmetricWidth
run_cmd liftTermElabM do SignatureGuard.compare `TensorTail.thresholds
run_cmd liftTermElabM do SignatureGuard.compare `WeakSpark.toSparsest
