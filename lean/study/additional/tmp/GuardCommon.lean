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
run_cmd liftTermElabM do SignatureGuard.compare `Allocation.division
run_cmd liftTermElabM do SignatureGuard.compare `Atlas.independent
run_cmd liftTermElabM do SignatureGuard.compare `Atlas.kernel
run_cmd liftTermElabM do SignatureGuard.compare `Atlas.mass
run_cmd liftTermElabM do SignatureGuard.compare `Atlas.recovery
run_cmd liftTermElabM do SignatureGuard.compare `Blocks.spark
run_cmd liftTermElabM do SignatureGuard.compare `Bridge.fixed
run_cmd liftTermElabM do SignatureGuard.compare `Bridge.forwardBackward
run_cmd liftTermElabM do SignatureGuard.compare `Bridge.nesting
run_cmd liftTermElabM do SignatureGuard.compare `Bridge.prox
run_cmd liftTermElabM do SignatureGuard.compare `Bridge.scale
run_cmd liftTermElabM do SignatureGuard.compare `CalcProx.change
run_cmd liftTermElabM do SignatureGuard.compare `CalcProx.quadratic
run_cmd liftTermElabM do SignatureGuard.compare `CalcProx.reflect
run_cmd liftTermElabM do SignatureGuard.compare `CalcProx.scale
run_cmd liftTermElabM do SignatureGuard.compare `CalcProx.shift
run_cmd liftTermElabM do SignatureGuard.compare `CircleGrid.disk
run_cmd liftTermElabM do SignatureGuard.compare `CircleGrid.sharp
run_cmd liftTermElabM do SignatureGuard.compare `CircleGrid.supremum
run_cmd liftTermElabM do SignatureGuard.compare `Demix.disjoint
run_cmd liftTermElabM do SignatureGuard.compare `Demix.intersection
run_cmd liftTermElabM do SignatureGuard.compare `Descent.disjoint_unit
run_cmd liftTermElabM do SignatureGuard.compare `Elastic.coord
run_cmd liftTermElabM do SignatureGuard.compare `Elastic.kkt
run_cmd liftTermElabM do SignatureGuard.compare `Fused.formula
run_cmd liftTermElabM do SignatureGuard.compare `Fused.lemmaA1
run_cmd liftTermElabM do SignatureGuard.compare `Fused.unique
run_cmd liftTermElabM do SignatureGuard.compare `Hard.optimalFactor
run_cmd liftTermElabM do SignatureGuard.compare `Hard.recovery
run_cmd liftTermElabM do SignatureGuard.compare `Isometry.coherence_bound
run_cmd liftTermElabM do SignatureGuard.compare `Isometry.monotone_constant
run_cmd liftTermElabM do SignatureGuard.compare `Lift.identity
run_cmd liftTermElabM do SignatureGuard.compare `Nets.both
run_cmd liftTermElabM do SignatureGuard.compare `Nets.large
run_cmd liftTermElabM do SignatureGuard.compare `OnePoint.kernel
run_cmd liftTermElabM do SignatureGuard.compare `Orders.failureOne
run_cmd liftTermElabM do SignatureGuard.compare `Orders.halfFirst
run_cmd liftTermElabM do SignatureGuard.compare `Orders.halfSecond
run_cmd liftTermElabM do SignatureGuard.compare `Orders.printed
run_cmd liftTermElabM do SignatureGuard.compare `ProjectionBound.lower
run_cmd liftTermElabM do SignatureGuard.compare `ProjectionBound.strong
run_cmd liftTermElabM do SignatureGuard.compare `Proximal.basis
run_cmd liftTermElabM do SignatureGuard.compare `Proximal.scalar
run_cmd liftTermElabM do SignatureGuard.compare `Proximal.shrinks
run_cmd liftTermElabM do SignatureGuard.compare `RealSpace.maximal
run_cmd liftTermElabM do SignatureGuard.compare `RealSpace.reflect
run_cmd liftTermElabM do SignatureGuard.compare `RealSpace.resolvent
run_cmd liftTermElabM do SignatureGuard.compare `RestrictedGram.transport
run_cmd liftTermElabM do SignatureGuard.compare `RowDisk.common
run_cmd liftTermElabM do SignatureGuard.compare `ShiftPanel.common
run_cmd liftTermElabM do SignatureGuard.compare `SlopeBound.coco
run_cmd liftTermElabM do SignatureGuard.compare `SlopeBound.descent
run_cmd liftTermElabM do SignatureGuard.compare `SlopeBound.dualFirm
run_cmd liftTermElabM do SignatureGuard.compare `SlopeBound.weak
run_cmd liftTermElabM do SignatureGuard.compare `SmallP.corollary
run_cmd liftTermElabM do SignatureGuard.compare `SmallP.normRule
run_cmd liftTermElabM do SignatureGuard.compare `SmallP.nullClassification
run_cmd liftTermElabM do SignatureGuard.compare `Smooth.fixed
run_cmd liftTermElabM do SignatureGuard.compare `Smooth.stationarity
run_cmd liftTermElabM do SignatureGuard.compare `SparseQP.objective
run_cmd liftTermElabM do SignatureGuard.compare `Split.finite
