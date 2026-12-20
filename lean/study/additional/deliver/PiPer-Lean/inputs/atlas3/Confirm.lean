import Sources
import Alternative
import Cost
import Profiles
import Weighted
import Splitting
import Fejer
import Bounded
import Dynamics
import Smooth
import Lifting
import Orders
import Growth
import Spectral
import Extremal
import WorstCase
import Normalized
import Packing
import Polytope
import NetBoth
import Compare
import Compression
import Margin
import Power
import Nonconvex
import PLink
import PNorm
import Threshold
import Attain
import Lines
import SignCases
import MedianCases
import GramCases
import Complete
import TailBound
import Six
import TailCases
import Isolate
import Generator
import Recipes
import Enumeration
import Simplex
import Rearrange
import Shell
import CRT
import ConstantsCRT
import Fused
import FuseRule
import TwoNodes
import Diagonal
import Cover
import PaperProof
import Scaling
import ScaleLink
import Elastic
import Regression
import Moments
import OnePoint
import Faces
import Crosswalk
import Demix
import SignedTest
open Lean Elab Command
namespace Confirm
theorem dr0 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (d : Split.Data H) (s : H) : Split.fixD d s ↔ Split.matchJ d s := Split.matchRule d s
theorem dr1 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (d : Split.Data H) (s : H) : Split.matchJ d s ↔ Split.balanced d s := Split.balance d s
theorem dr2 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (d : Split.Data H) (s : H) : Split.fixD d s ↔ Split.fixR d s := Split.reflected d s
theorem dr3 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (d : Split.Data H) (s : H) : Split.fixD d s ↔ Split.fixPair d s := Split.pair d s
theorem dr4 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (d : Split.Data H) (s : H) : Split.solved d (d.Q s) ↔ Split.shadow d (d.Q s) := Split.recover d (d.Q s)
theorem dr5 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (d : Split.Data H) (s : H) : Split.solved d (d.Q s) ↔ Split.lifted d (d.Q s) := Split.inclusion d (d.Q s)
theorem dr6 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (d : Split.Data H) (_s : H) : Split.solvable d ↔ Split.hasD d := Split.existence d
theorem dr7 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (d : Split.Data H) (_s : H) : Split.hasD d ↔ Split.hasR d := Split.existsReflection d
theorem dr8 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (d : Split.Data H) (_s : H) : Split.hasD d ↔ Split.hasPair d := Split.existsPair d
theorem dr9 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (d : Split.Data H) (s : H) : Split.fixD d s → Split.solved d (d.Q s) := Split.atPoint d s
theorem dr10 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (d : Split.Data H) (s : H) : Split.solved d (d.Q s) → Split.solvable d := Split.fromPoint d (d.Q s)
theorem dr11 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (d : Split.Data H) (_s : H) : Split.hasD d → Split.allBounded d := Split.allOrbits d
theorem dr12 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (d : Split.Data H) (_s : H) : Split.allBounded d → Split.oneBounded d := Split.oneOrbit d
theorem dr13 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (d : Split.Data H) (_s : H) : Split.oneBounded d → Split.meansBounded d := Split.means d
theorem dr14 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (d : Split.Data H) (_s : H) : Split.meansBounded d → Split.hasD d := Split.averagedConverse d
theorem dr15 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (d : Split.Data H) (_s : H) : Split.hasD d → Split.allLimit d := Split.allConverge d
theorem dr16 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (d : Split.Data H) (_s : H) : Split.allLimit d → Split.oneLimit d := Split.oneConverges d
theorem dr17 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (d : Split.Data H) (_s : H) : Split.oneLimit d → Split.hasD d := Split.fromLimit d
theorem dr18 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (d : Split.Data H) (_s : H) : Split.hasD d → Split.shadowLimit d := Split.projected d
theorem dr19 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (d : Split.Data H) (_s : H) : Split.shadowLimit d → Split.solvable d := Split.fromProjected d
theorem smooth0 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (b : Smooth.Both H) (s : H) : Split.fixD (Smooth.split b) s ↔ Split.matchJ (Smooth.split b) s := Split.matchRule (Smooth.split b) s
theorem smooth1 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (b : Smooth.Both H) (s : H) : Split.matchJ (Smooth.split b) s ↔ Split.balanced (Smooth.split b) s := Split.balance (Smooth.split b) s
theorem smooth2 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (b : Smooth.Both H) (s : H) : Split.fixD (Smooth.split b) s ↔ Split.fixR (Smooth.split b) s := Split.reflected (Smooth.split b) s
theorem smooth3 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (b : Smooth.Both H) (s : H) : Split.fixD (Smooth.split b) s ↔ Split.fixPair (Smooth.split b) s := Split.pair (Smooth.split b) s
theorem smooth4 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (b : Smooth.Both H) (s : H) : Split.solved (Smooth.split b) ((Smooth.split b).Q s) ↔ Split.shadow (Smooth.split b) ((Smooth.split b).Q s) := Split.recover (Smooth.split b) ((Smooth.split b).Q s)
theorem smooth5 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (b : Smooth.Both H) (s : H) : Split.solved (Smooth.split b) ((Smooth.split b).Q s) ↔ Split.lifted (Smooth.split b) ((Smooth.split b).Q s) := Split.inclusion (Smooth.split b) ((Smooth.split b).Q s)
theorem smooth6 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (b : Smooth.Both H) (_s : H) : Split.solvable (Smooth.split b) ↔ Split.hasD (Smooth.split b) := Split.existence (Smooth.split b)
theorem smooth7 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (b : Smooth.Both H) (_s : H) : Split.hasD (Smooth.split b) ↔ Split.hasR (Smooth.split b) := Split.existsReflection (Smooth.split b)
theorem smooth8 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (b : Smooth.Both H) (_s : H) : Split.hasD (Smooth.split b) ↔ Split.hasPair (Smooth.split b) := Split.existsPair (Smooth.split b)
theorem smooth9 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (b : Smooth.Both H) (s : H) : Split.fixD (Smooth.split b) s → Split.solved (Smooth.split b) ((Smooth.split b).Q s) := Split.atPoint (Smooth.split b) s
theorem smooth10 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (b : Smooth.Both H) (s : H) : Split.solved (Smooth.split b) ((Smooth.split b).Q s) → Split.solvable (Smooth.split b) := Split.fromPoint (Smooth.split b) ((Smooth.split b).Q s)
theorem smooth11 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (b : Smooth.Both H) (_s : H) : Split.hasD (Smooth.split b) → Split.allBounded (Smooth.split b) := Split.allOrbits (Smooth.split b)
theorem smooth12 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (b : Smooth.Both H) (_s : H) : Split.allBounded (Smooth.split b) → Split.oneBounded (Smooth.split b) := Split.oneOrbit (Smooth.split b)
theorem smooth13 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (b : Smooth.Both H) (_s : H) : Split.oneBounded (Smooth.split b) → Split.meansBounded (Smooth.split b) := Split.means (Smooth.split b)
theorem smooth14 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (b : Smooth.Both H) (_s : H) : Split.meansBounded (Smooth.split b) → Split.hasD (Smooth.split b) := Split.averagedConverse (Smooth.split b)
theorem smooth15 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (b : Smooth.Both H) (_s : H) : Split.hasD (Smooth.split b) → Split.allLimit (Smooth.split b) := Split.allConverge (Smooth.split b)
theorem smooth16 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (b : Smooth.Both H) (_s : H) : Split.allLimit (Smooth.split b) → Split.oneLimit (Smooth.split b) := Split.oneConverges (Smooth.split b)
theorem smooth17 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (b : Smooth.Both H) (_s : H) : Split.oneLimit (Smooth.split b) → Split.hasD (Smooth.split b) := Split.fromLimit (Smooth.split b)
theorem smooth18 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (b : Smooth.Both H) (_s : H) : Split.hasD (Smooth.split b) → Split.shadowLimit (Smooth.split b) := Split.projected (Smooth.split b)
theorem smooth19 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (b : Smooth.Both H) (_s : H) : Split.shadowLimit (Smooth.split b) → Split.solvable (Smooth.split b) := Split.fromProjected (Smooth.split b)
theorem smooth20 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (b : Smooth.Both H) (s : H) : Smooth.minimum b.toModel ((Smooth.split b).Q s) ↔ Smooth.stationary b.toModel ((Smooth.split b).Q s) := Smooth.stationarity b.toModel ((Smooth.split b).Q s)
theorem smooth21 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (b : Smooth.Both H) (s : H) : Smooth.stationary b.toModel ((Smooth.split b).Q s) ↔ Smooth.variational b.toModel ((Smooth.split b).Q s) := Smooth.inequality b.toModel ((Smooth.split b).Q s)
theorem smooth22 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (b : Smooth.Both H) (s : H) : Smooth.stationary b.toModel ((Smooth.split b).Q s) ↔ Smooth.forward b.toModel ((Smooth.split b).Q s) := Smooth.fixed b.toModel ((Smooth.split b).Q s)
theorem smooth23 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (b : Smooth.Both H) (s : H) : Smooth.forward b.toModel ((Smooth.split b).Q s) ↔ Split.solved (Smooth.split b) ((Smooth.split b).Q s) := Smooth.common b ((Smooth.split b).Q s)
theorem smooth24 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (b : Smooth.Both H) (s : H) : Smooth.minimum b.toModel ((Smooth.split b).Q s) ↔ Split.shadow (Smooth.split b) ((Smooth.split b).Q s) := Smooth.link b ((Smooth.split b).Q s)
theorem lift0 {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] (d : RealSpace.Pair E H) (κ : ℝ) (h : 0 < κ) : Lift.tight d κ ↔ Lift.sectionRight d κ := Lift.sectionRule d κ h
theorem lift1 {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] (d : RealSpace.Pair E H) (κ : ℝ) (_h : 0 < κ) : Lift.tight d κ ↔ Lift.adjointNorm d κ := Lift.adjointRule d κ
theorem lift2 {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] (d : RealSpace.Pair E H) (κ : ℝ) (_h : 0 < κ) : Lift.sectionRight d κ ↔ Lift.least d κ := Lift.leastRule d κ
theorem lift3 {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] (d : RealSpace.Pair E H) (κ : ℝ) (_h : 0 < κ) : Lift.sectionRight d κ → Lift.recovers d κ := Lift.recoverRule d κ
theorem lift4 {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] (d : RealSpace.Pair E H) (κ : ℝ) (_h : 0 < κ) : Lift.recovers d κ → Lift.constantTest d κ := Lift.constRule d κ
theorem lift5 {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] (d : RealSpace.Pair E H) (κ : ℝ) (_h : 0 < κ) : Lift.constantTest d κ → Lift.sectionRight d κ := Lift.sectionBack d κ
theorem spectral0 (p : Orders.Params) : Orders.below p ↔ Orders.gapTest p := Orders.scalarRule p
theorem spectral1 (p : Orders.Params) : Orders.gapTest p ↔ Orders.interval p := Orders.intervalRule p
theorem spectral2 (p : Orders.Params) : Orders.gapTest p → Orders.uniform p := Orders.uniformRule p
theorem spectral3 (p : Orders.Params) : Orders.uniform p → Orders.pointwise p := Orders.specializeRule p
theorem spectral4 (p : Orders.Params) : Orders.pointwise p → Orders.witness p := Orders.testRule p
theorem spectral5 (p : Orders.Params) : Orders.witness p → Orders.gapTest p := Orders.worstRule p
theorem nets0 {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] (s : Finset H) (r : ℝ) (_hpos : 0 < r) (_hne : s.Nonempty) : Nets.contained s r ↔ Nets.dilate s r := Nets.scale s r _hpos
theorem nets1 {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] (s : Finset H) (r : ℝ) (_hpos : 0 < r) (_hne : s.Nonempty) : Nets.contained s r ↔ Nets.faces s r := Nets.halfspaces s r
theorem nets2 {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] (s : Finset H) (r : ℝ) (_hpos : 0 < r) (_hne : s.Nonempty) : Nets.faces s r ↔ Nets.sample s r := Nets.sampleRule s r _hpos
theorem nets3 {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] (s : Finset H) (r : ℝ) (_hpos : 0 < r) (_hne : s.Nonempty) : Nets.sample s r ↔ Nets.dual s r := Nets.polar s r _hpos _hne
theorem blocks0 {I H : Type} [DecidableEq I] [NormedAddCommGroup H] [InnerProductSpace ℝ H] (a : I → H) (k : ℕ) (δ : ℝ) (_hd : 0 ≤ δ) : Orders.RIP a k δ ↔ Isometry.bound (Orders.centered a) k δ := Orders.centeredRule a k δ
theorem blocks1 {I H : Type} [DecidableEq I] [NormedAddCommGroup H] [InnerProductSpace ℝ H] (a : I → H) (k : ℕ) (δ : ℝ) (_hd : 0 ≤ δ) : Orders.RIP a k δ ↔ Descent.sandwich (Orders.centered a) k δ := Orders.quadraticRule a k δ
theorem blocks2 {I H : Type} [DecidableEq I] [NormedAddCommGroup H] [InnerProductSpace ℝ H] (a : I → H) (k : ℕ) (δ : ℝ) (_hd : 0 ≤ δ) : Orders.RIP a k δ ↔ Orders.windows a k δ := Orders.windowsRule a k δ
theorem blocks3 {I H : Type} [DecidableEq I] [NormedAddCommGroup H] [InnerProductSpace ℝ H] (a : I → H) (k : ℕ) (δ : ℝ) (_hd : 0 ≤ δ) : Isometry.bound (Orders.centered a) k δ ↔ Orders.mixed a k δ := Orders.mixedRule a k δ
theorem blocks4 {I H : Type} [DecidableEq I] [NormedAddCommGroup H] [InnerProductSpace ℝ H] (a : I → H) (k : ℕ) (δ : ℝ) (_hd : 0 ≤ δ) : Orders.mixed a k δ → Orders.radius a k δ := Orders.normRule a k δ _hd
theorem blocks5 {I H : Type} [DecidableEq I] [NormedAddCommGroup H] [InnerProductSpace ℝ H] (a : I → H) (k : ℕ) (δ : ℝ) (_hd : 0 ≤ δ) : Orders.radius a k δ → Isometry.bound (Orders.centered a) k δ := Orders.fromNorm a k δ _hd
theorem power0 {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F] (A : (I → ℝ) →L[ℝ] F) (k : ℕ) : SmallP.spark A k ↔ SmallP.injective A k := SmallP.sparkRule A k
theorem power1 {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F] (A : (I → ℝ) →L[ℝ] F) (k : ℕ) : SmallP.spark A k → SmallP.margin A k := SmallP.uniformMargin A k
theorem power2 {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F] (A : (I → ℝ) →L[ℝ] F) (k : ℕ) : SmallP.margin A k → SmallP.spark A k := SmallP.marginBack A k
theorem power3 {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F] (A : (I → ℝ) →L[ℝ] F) (k : ℕ) : SmallP.margin A k → SmallP.eventualNull A k := SmallP.powers A k
theorem power4 {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F] (A : (I → ℝ) →L[ℝ] F) (k : ℕ) : SmallP.eventualNull A k → SmallP.eventualExact A k := SmallP.earlyRule A k
theorem power5 {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F] (A : (I → ℝ) →L[ℝ] F) (k : ℕ) : SmallP.eventualNull A k → SmallP.oneNull A k := SmallP.pickNull A k
theorem power6 {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F] (A : (I → ℝ) →L[ℝ] F) (k : ℕ) : SmallP.oneNull A k → SmallP.oneExact A k := SmallP.chooseRule A k
theorem power7 {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F] (A : (I → ℝ) →L[ℝ] F) (k : ℕ) : SmallP.eventualExact A k → SmallP.oneExact A k := SmallP.pickExact A k
theorem power8 {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F] (A : (I → ℝ) →L[ℝ] F) (k : ℕ) : SmallP.oneExact A k → SmallP.injective A k := SmallP.closeRule A k
theorem power9 {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F] (A : (I → ℝ) →L[ℝ] F) (k : ℕ) : SmallP.eventualExact A k ↔ SmallP.eventualQ A k := SmallP.normAll A k
theorem power10 {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F] (A : (I → ℝ) →L[ℝ] F) (k : ℕ) : SmallP.spark A k → Scaling.bounds A k := Scaling.fromKernel A k
theorem power11 {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F] (A : (I → ℝ) →L[ℝ] F) (k : ℕ) : Scaling.bounds A k → Scaling.scalable A k := Scaling.choose A k
theorem power12 {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F] (A : (I → ℝ) →L[ℝ] F) (k : ℕ) : Scaling.scalable A k → SmallP.spark A k := Scaling.necessary A k
theorem power13 {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F] (A : (I → ℝ) →L[ℝ] F) (k : ℕ) : Scaling.fixedScale A k → Scaling.scalable A k := Scaling.sufficient A k
theorem hard0 {I : Type} [Fintype I] [DecidableEq I] (x : I → ℝ) (s : Finset I) : Hard.largest x s → Hard.maximum x s := Hard.select x s
theorem hard1 {I : Type} [Fintype I] [DecidableEq I] (x : I → ℝ) (s : Finset I) : Hard.maximum x s → Hard.largest x s := Hard.exchange x s
theorem hard2 {I : Type} [Fintype I] [DecidableEq I] (x : I → ℝ) (s : Finset I) : Hard.maximum x s ↔ Hard.tail x s := Hard.tailRule x s
theorem hard3 {I : Type} [Fintype I] [DecidableEq I] (x : I → ℝ) (s : Finset I) : Hard.tail x s → Hard.best x s := Hard.bestRule x s
theorem hard4 {I : Type} [Fintype I] [DecidableEq I] (x : I → ℝ) (s : Finset I) : Hard.best x s → Hard.allCuts x s := Hard.restrictRule x s
theorem hard5 {I : Type} [Fintype I] [DecidableEq I] (x : I → ℝ) (s : Finset I) : Hard.allCuts x s ↔ Hard.tail x s := Hard.cutRule x s
theorem fused0 (P : ℝ → ℝ) : Proximal.firm P ↔ Proximal.intervals P := Proximal.firm_iff P
theorem fused1 (P : ℝ → ℝ) : Proximal.intervals P ↔ Fused.preserves P := Fused.scalar P
theorem fused2 (P : ℝ → ℝ) : Fused.preserves P ↔ Fused.splits P := Fused.lift P
theorem fused3 (P : ℝ → ℝ) : Proximal.firm P ↔ Fused.splits P := Fused.bridge P
theorem elastic0 {I : Type} [Fintype I] [DecidableEq I] (d : Elastic.Data I) : Elastic.optimal d → Elastic.lineTest d := Elastic.restrict d
theorem elastic1 {I : Type} [Fintype I] [DecidableEq I] (d : Elastic.Data I) : Elastic.lineTest d → Elastic.support d := Elastic.lineRule d
theorem elastic2 {I : Type} [Fintype I] [DecidableEq I] (d : Elastic.Data I) : Elastic.support d → Elastic.optimal d := Elastic.upper d
theorem elastic3 {I : Type} [Fintype I] [DecidableEq I] (d : Elastic.Data I) : Elastic.support d ↔ Elastic.balance d := Elastic.boxRule d
theorem elastic4 {I : Type} [Fintype I] [DecidableEq I] (d : Elastic.Data I) : Elastic.balance d ↔ Elastic.coordinate d := Elastic.coord d
theorem elastic5 {I : Type} [Fintype I] [DecidableEq I] (d : Elastic.Data I) : Elastic.support d ↔ Elastic.fixed d := Elastic.fixedRule d
theorem point0 {I F : Type} [Fintype I] [AddCommGroup F] [Module ℝ F] (A : (I → ℝ) →ₗ[ℝ] F) (x : I → ℝ) : OnePoint.unique A.toAddMonoidHom x ↔ OnePoint.noKernel A.toAddMonoidHom x := OnePoint.kernel A.toAddMonoidHom x
theorem point1 {I F : Type} [Fintype I] [AddCommGroup F] [Module ℝ F] (A : (I → ℝ) →ₗ[ℝ] F) (x : I → ℝ) : OnePoint.noKernel A.toAddMonoidHom x ↔ OnePoint.epi A.toAddMonoidHom x := OnePoint.epiRule A.toAddMonoidHom x
theorem point2 {I F : Type} [Fintype I] [AddCommGroup F] [Module ℝ F] (A : (I → ℝ) →ₗ[ℝ] F) (x : I → ℝ) : OnePoint.epi A.toAddMonoidHom x ↔ OnePoint.slackForm A.toAddMonoidHom x := OnePoint.slackRule A.toAddMonoidHom x
theorem point3 {I F : Type} [Fintype I] [AddCommGroup F] [Module ℝ F] (A : (I → ℝ) →ₗ[ℝ] F) (x : I → ℝ) : OnePoint.epi A.toAddMonoidHom x → OnePoint.split A.toAddMonoidHom x := OnePoint.splitRule A.toAddMonoidHom x
theorem point4 {I F : Type} [Fintype I] [AddCommGroup F] [Module ℝ F] (A : (I → ℝ) →ₗ[ℝ] F) (x : I → ℝ) : OnePoint.split A.toAddMonoidHom x → OnePoint.unique A.toAddMonoidHom x := OnePoint.splitBack A.toAddMonoidHom x
theorem point5 {I F : Type} [Fintype I] [AddCommGroup F] [Module ℝ F] (A : (I → ℝ) →ₗ[ℝ] F) (x : I → ℝ) : OnePoint.unique A.toAddMonoidHom x ↔ FibreTest.test A x := FibreTest.strict A x
theorem point6 {I F : Type} [Fintype I] [AddCommGroup F] [Module ℝ F] (A : (I → ℝ) →ₗ[ℝ] F) (x : I → ℝ) : FibreTest.least A x ↔ FibreTest.weakTest A x := FibreTest.optimal A x
theorem point7 {I F : Type} [Fintype I] [AddCommGroup F] [Module ℝ F] (A : (I → ℝ) →ₗ[ℝ] F) (x : I → ℝ) : OnePoint.unique A.toAddMonoidHom x → FibreTest.least A x := FibreTest.forget A x
theorem moments0 {I : Type} [Fintype I] [DecidableEq I] (a : I → ℝ) (m k : ℕ) (_size : 2*k ≤ m) (_positive : 0 < k) : Moments.distinct a → Moments.full a m := Moments.rankRule a m
theorem moments1 {I : Type} [Fintype I] [DecidableEq I] (a : I → ℝ) (m k : ℕ) (_size : 2*k ≤ m) (_positive : 0 < k) : Moments.full a m → Moments.unique a m k := Moments.recoverRule a m k _size
theorem moments2 {I : Type} [Fintype I] [DecidableEq I] (a : I → ℝ) (m k : ℕ) (_size : 2*k ≤ m) (_positive : 0 < k) : Moments.unique a m k → Moments.single a m := Moments.columnRule a m k _positive
theorem moments3 {I : Type} [Fintype I] [DecidableEq I] (a : I → ℝ) (m k : ℕ) (_size : 2*k ≤ m) (_positive : 0 < k) : Moments.single a m → Moments.distinct a := Moments.distinctRule a m
theorem moments4 {I : Type} [Fintype I] [DecidableEq I] (a : I → ℝ) (m k : ℕ) (_size : 2*k ≤ m) (_positive : 0 < k) : Moments.decode a m k ↔ Moments.unique a m k := Moments.decoderRule a m k
theorem faces0 {I F : Type} [Fintype I] [AddCommGroup F] [Module ℝ F] (A : (I → ℝ) →ₗ[ℝ] F) (S : Finset I) : SignedFace.exactOn A S ↔ SignedFace.unitRule A S := SignedFace.sphere A S
theorem faces1 {I F : Type} [Fintype I] [AddCommGroup F] [Module ℝ F] (A : (I → ℝ) →ₗ[ℝ] F) (S : Finset I) : SignedFace.unitRule A S → SignedFace.projected A S := SignedFace.faceRule A S
theorem faces2 {I F : Type} [Fintype I] [AddCommGroup F] [Module ℝ F] (A : (I → ℝ) →ₗ[ℝ] F) (S : Finset I) : SignedFace.projected A S → SignedFace.saturated A S := SignedFace.pull A S
theorem faces3 {I F : Type} [Fintype I] [AddCommGroup F] [Module ℝ F] (A : (I → ℝ) →ₗ[ℝ] F) (S : Finset I) : SignedFace.saturated A S → SignedFace.unitRule A S := SignedFace.back A S
theorem demix0 {E : Type} [AddCommGroup E] [Module ℝ E] (d : Demix.Problem E) : Demix.success d ↔ Demix.single d := Demix.first d
theorem demix1 {E : Type} [AddCommGroup E] [Module ℝ E] (d : Demix.Problem E) : Demix.reversed d ↔ Demix.single d := Demix.second d
theorem demix2 {E : Type} [AddCommGroup E] [Module ℝ E] (d : Demix.Problem E) : Demix.single d ↔ Demix.separated d := Demix.disjoint d
theorem demix3 {E : Type} [AddCommGroup E] [Module ℝ E] (d : Demix.Problem E) : Demix.separated d ↔ Demix.trivial d := Demix.intersection d
end Confirm
run_cmd do
  for name in [`Sources.smallRoom,`Sources.consequence,`Sources.ker,`Sources.frameMu,`Sources.frameKer,`Sources.preservesMixed,`Sources.baseSmall,`Sources.baseStrong,`Sources.baseDet,`Sources.indispensableMu,`Sources.indispensableLower,`Sources.indispensableStrong,`Sources.indispensableDet,`Sources.unevenKer,`Sources.unevenNe,`Sources.unevenNeg,`Sources.alternativeStrong,`Cost.derive,`Cost.apart,`Cost.other,`Cost.passes,`Cost.hits,`Cost.lowerBound,`Cost.plainOK,`Cost.paidOK,`Cost.optimum,`Cost.failure,`Cost.passesAtom,`Cost.admissible,`Cost.minSize,`Cost.achievesStarters,`Cost.allProfiles,`Cost.splitCost,`Cost.entryBound,`Cost.bound,`Cost.priceOpt,`Cost.weightedMinimum,`Split.matchRule,`Split.balance,`Split.twice,`Split.reflected,`Split.pair,`Split.inclusion,`Split.recover,`Split.existence,`Split.existsReflection,`Split.existsPair,`Split.ofMonotone,`Split.reflectLip,`Split.firm,`Split.energyStep,`Split.shift,`Descent3.continuous,`Descent3.distances,`Descent3.drop,`Descent3.budget,`Descent3.residual,`Descent3.cluster,`Descent3.convergence,`Split.finite,`Averages.centerBound,`Averages.defect,`Averages.clusterFixed,`Averages.fixed,`Split.recurrence,`Split.allOrbits,`Split.oneOrbit,`Split.means,`Split.averagedConverse,`Split.allConverge,`Split.oneConverges,`Split.fromLimit,`Split.projected,`Split.fromProjected,`Split.atPoint,`Split.fromPoint,`Split.pointReverseFails,`Split.existenceReverseFails,`Split.projectedReverseFails,`Smooth.monotone,`Smooth.identifies,`Smooth.stationarity,`Smooth.fixed,`Smooth.inequality,`Smooth.common,`Smooth.link,`Lift.sectionRule,`Lift.recoverRule,`Lift.constRule,`Lift.sectionBack,`Lift.adjointRule,`Lift.leastRule,`Lift.formula,`Lift.identity,`Orders.eraseSum,`Orders.eraseGap,`Orders.pairDiff,`Orders.pairBound,`Orders.inductionBound,`Orders.extrapolate,`Orders.global,`Orders.repair,`Orders.printed,`Orders.halfFirst,`Orders.halfSecond,`Orders.spectralInterval,`Orders.single,`Orders.exactOne,`Orders.exactFive,`Orders.exactRestricted,`Orders.failureOne,`Orders.gram,`Orders.quadratic,`Orders.sumEstimate,`Orders.template,`Orders.necessaryUpper,`Orders.necessaryLower,`Orders.admissible,`Orders.sharp,`Orders.scalarRule,`Orders.intervalRule,`Orders.worstRule,`Orders.uniformRule,`Orders.specializeRule,`Orders.testRule,`Orders.iffUniform,`Orders.unitGain,`Orders.sharpUnit,`Nets.volume,`Nets.enlarge,`Nets.net,`Nets.scale,`Nets.halfspaces,`Nets.dominates,`Nets.sampleRule,`Nets.polar,`Nets.coverSample,`Nets.both,`Nets.large,`Nets.noCoverConverse,`Orders.centeredError,`Orders.centeredRule,`Orders.quadraticRule,`Orders.extend,`Orders.restrict,`Orders.doubled,`Orders.foucart,`Orders.crossBlock,`Orders.mixedRule,`Orders.normRule,`Orders.fromNorm,`Orders.windowsRule,`SmallP.compactDirections,`SmallP.uniformMargin,`SmallP.marginBack,`SmallP.sparkRule,`SmallP.rangeP,`SmallP.normalNull,`SmallP.homogeneous,`SmallP.powers,`SmallP.partialPower,`SmallP.subadd,`SmallP.uniqueRule,`SmallP.returnRule,`SmallP.earlyRule,`SmallP.pickNull,`SmallP.pickExact,`SmallP.chooseRule,`SmallP.closeRule,`SmallP.classification,`SmallP.reverseRule,`SmallP.nullClassification,`SmallP.supportSum,`SmallP.fromRip,`SmallP.corollary,`SmallP.normRule,`SmallP.normAll,`Hard.triangle,`Hard.sparseCut,`Hard.error,`Hard.slack,`Hard.tailRule,`Hard.cutRule,`Hard.bestRule,`Hard.restrictRule,`Hard.exchange,`Hard.select,`Hard.recovery,`Hard.existsLargest,`Hard.optimalFactor,`Fibres.zeroLoss,`Fibres.minimizerRule,`Fibres.minimizerExact,`Fibres.existsOpt,`Fibres.continuousRule,`Lines.continuousMap,`Lines.scale,`Lines.gramGood,`Lines.kernel,`Lines.inKer,`Lines.positive,`Lines.suppKer,`Lines.badRank,`Lines.smallSet,`Lines.full,`Lines.rankGood,`Lines.rankCollision,`Lines.rankFails,`Lines.uniqueGood,`Lines.uniqueFails,`Lines.four,`Lines.goodC,`Lines.badF,`Lines.goodD,`Lines.badDF,`Lines.noID,`Lines.goodF,`Lines.strongGood,`Lines.noD,`Lines.moderateFails,`Lines.exactGood,`Lines.fibre3,`Lines.three,`Lines.moderateGood,`Lines.demandFails,`Tables.rank,`Tables.pos,`Tables.strong,`Tables.product,`Tables.quadratic,`Tables.badCoherence,`Tables.goodRip,`Tables.upperGood,`Tables.upperFails,`Tables.orthGood,`Tables.orthFails,`Complete.reduceAtom,`Complete.decidePair,`Complete.sound,`Complete.special,`Complete.complete,`Complete.classification,`Complete.linearClassification,`Shrink.coordinate,`Shrink.descent,`Shrink.tail,`Six.ci,`Six.raw,`Six.kernel,`Six.scale,`Six.size,`Six.six,`Six.totals,`Six.preserves,`Six.mass,`Six.gap,`Six.enough,`Six.notEnough,`Six.symmetric,`Six.maxG,`Six.relation,`Six.comp,`Six.compMu,`Six.sizeRoom,`Six.sizeSmall,`Six.smallMu,`Six.smallLower,`Six.exact,`Six.det,`Separate.tinyFails,`Separate.tinyRip,`Separate.tinyGiven,`Separate.fill,`Separate.noTail,`Separate.withTail,`Separate.isolate,`Separate.basis,`Separate.plainMem,`Separate.split,`Separate.memo,`Separate.mixed,`Separate.srcSpec,`Separate.srcReverse,`Separate.srcHit,`Separate.formula,`Separate.parts,`Separate.apart,`Separate.four,`Separate.unique,`Separate.count,`Separate.minimum,`Separate.allMinimal,`Simplex.delta,`Simplex.cross,`Simplex.length,`Simplex.gram,`Simplex.normalized,`Simplex.fourth,`Simplex.vanishes,`Simplex.zeroOptimal,`Simplex.contradiction,`Noisy.dominate,`Noisy.sumMass,`Noisy.dualMass,`Noisy.transfer,`Noisy.cone,`Noisy.energy,`Noisy.square,`Noisy.nonneg,`Noisy.inside,`Noisy.select,`Noisy.residual,`Noisy.algebra,`Noisy.stability,`Noisy.threshold,`Noisy.theorem12,`Noisy.estimate,`Noisy.numeric,`Noisy.theorem11,`Fused.formula,`Fused.threshold,`Fused.scalar,`Fused.lift,`Fused.bridge,`Fused.subadd,`Fused.point,`Fused.transfer,`Fused.compose,`Fused.lemmaA1,`Fused.translate,`Fused.shifted,`Fused.two,`Fused.wrongOrder,`Fused.strong,`Fused.unique,`Reading.packing,`Reading.upper,`Reading.sums,`Reading.perPaper,`Reading.lower,`Reading.essential,`Scaling.oneEntry,`Scaling.scaling,`Scaling.zero,`Scaling.positive,`Scaling.closed,`Scaling.compact,`Scaling.fromKernel,`Scaling.choose,`Scaling.necessary,`Scaling.criterion,`Scaling.sufficient,`Scaling.exampleKernel,`Scaling.unscaledFails,`Scaling.lostScale,`Elastic.slopes,`Elastic.boxRule,`Elastic.fixedRule,`Elastic.coord,`Elastic.upper,`Elastic.restrict,`Elastic.lineRule,`Elastic.identity,`Elastic.reduction,`Elastic.kkt,`Moments.cancel,`Moments.rankRule,`Moments.recoverRule,`Moments.columnRule,`Moments.distinctRule,`Moments.decoderRule,`OnePoint.kernel,`OnePoint.epiRule,`OnePoint.slackRule,`OnePoint.splitRule,`OnePoint.splitBack,`SignedFace.normalAt,`SignedFace.bounded,`SignedFace.faceFits,`SignedFace.scaled,`SignedFace.sphere,`SignedFace.faceRule,`SignedFace.pull,`SignedFace.back,`SignedFace.unitMass,`SignedFace.common,`SignedFace.bridge,`SignedFace.fixedTarget,`Moments.oneRow,`Demix.segment,`Demix.first,`Demix.second,`Demix.disjoint,`Demix.intersection,`FibreTest.sizePos,`FibreTest.exactStep,`FibreTest.special,`FibreTest.lower,`FibreTest.neg,`FibreTest.strict,`FibreTest.optimal,`FibreTest.forget,`FibreTest.tie,`Confirm.dr0,`Confirm.dr1,`Confirm.dr2,`Confirm.dr3,`Confirm.dr4,`Confirm.dr5,`Confirm.dr6,`Confirm.dr7,`Confirm.dr8,`Confirm.dr9,`Confirm.dr10,`Confirm.dr11,`Confirm.dr12,`Confirm.dr13,`Confirm.dr14,`Confirm.dr15,`Confirm.dr16,`Confirm.dr17,`Confirm.dr18,`Confirm.dr19,`Confirm.smooth0,`Confirm.smooth1,`Confirm.smooth2,`Confirm.smooth3,`Confirm.smooth4,`Confirm.smooth5,`Confirm.smooth6,`Confirm.smooth7,`Confirm.smooth8,`Confirm.smooth9,`Confirm.smooth10,`Confirm.smooth11,`Confirm.smooth12,`Confirm.smooth13,`Confirm.smooth14,`Confirm.smooth15,`Confirm.smooth16,`Confirm.smooth17,`Confirm.smooth18,`Confirm.smooth19,`Confirm.smooth20,`Confirm.smooth21,`Confirm.smooth22,`Confirm.smooth23,`Confirm.smooth24,`Confirm.lift0,`Confirm.lift1,`Confirm.lift2,`Confirm.lift3,`Confirm.lift4,`Confirm.lift5,`Confirm.spectral0,`Confirm.spectral1,`Confirm.spectral2,`Confirm.spectral3,`Confirm.spectral4,`Confirm.spectral5,`Confirm.nets0,`Confirm.nets1,`Confirm.nets2,`Confirm.nets3,`Confirm.blocks0,`Confirm.blocks1,`Confirm.blocks2,`Confirm.blocks3,`Confirm.blocks4,`Confirm.blocks5,`Confirm.power0,`Confirm.power1,`Confirm.power2,`Confirm.power3,`Confirm.power4,`Confirm.power5,`Confirm.power6,`Confirm.power7,`Confirm.power8,`Confirm.power9,`Confirm.power10,`Confirm.power11,`Confirm.power12,`Confirm.power13,`Confirm.hard0,`Confirm.hard1,`Confirm.hard2,`Confirm.hard3,`Confirm.hard4,`Confirm.hard5,`Confirm.fused0,`Confirm.fused1,`Confirm.fused2,`Confirm.fused3,`Confirm.elastic0,`Confirm.elastic1,`Confirm.elastic2,`Confirm.elastic3,`Confirm.elastic4,`Confirm.elastic5,`Confirm.point0,`Confirm.point1,`Confirm.point2,`Confirm.point3,`Confirm.point4,`Confirm.point5,`Confirm.point6,`Confirm.point7,`Confirm.moments0,`Confirm.moments1,`Confirm.moments2,`Confirm.moments3,`Confirm.moments4,`Confirm.faces0,`Confirm.faces1,`Confirm.faces2,`Confirm.faces3,`Confirm.demix0,`Confirm.demix1,`Confirm.demix2,`Confirm.demix3] do
    let some (.thmInfo _) := (← getEnv).find? name | throwError "missing theorem {name}"
    let ax ← collectAxioms name
    unless ax.all (fun a => [`propext,`Classical.choice,`Quot.sound].contains a) do
      throwError "unexpected axioms {name} {ax}"
    IO.println s!"VALID {name}"
