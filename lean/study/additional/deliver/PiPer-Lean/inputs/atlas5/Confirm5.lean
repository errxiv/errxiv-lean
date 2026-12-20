import PatchMetric
import Pullback
import NativeMetric
import MetricCases
import GaussianTest
import TailRepair
import CodecLink
import OneColumn
import RangeCert
import RangeReturn
import RangeCost
import WeakSpark
import SparkCases
import CoherenceEdge
import SparkLink
import ShiftedTail
import TailSample
import Experiment
import FiniteLayer
import TensorTail
import NoProduct
import NoFlip
import HoeffdingStep
import Hoeffding
import RankDual
import TruncatedFit
import LocalGap
import LineSearch
import SupportPeak
import HalfZero
import HalfPaper
import HalfFix
import HalfComplex
import HardProjection
import HardBoundary
import ExpFamily
import ExpLaw
import ExpFail
import Pivot
import PivotLink
import PivotCases
import PivotProfiles
import DegreeLog
import PowerLocal
import PowerEdge
import KroneckerCoh
import Paper5
import Biregular
import SplitRight
import JointSupport
import RankInstance
import CircleGrid
import CircleMoment
import BernsteinDisk
import CircleSharp
import GridStep
import GaugeLaw
import GaugeTransfer
import GaugeModel
import GaugeCases
import SharedRecovery
import CheckProfiles
import FourContexts
import FourPrice
import GreedyBound
import GreedyPath
import GreedyEdge
import GreedySharp
import GreedyCriteria
import MeshMoment
import MeshPlane
import MeshWidth
import MeshFail
import TightNoise
import HalfNoise
import NoiseEdge
import NullRisk
import BitSystem
import BitCode
import BitBalance
import BitRepair
import BitTail
import BitSuccess
import PositivePart
import PositiveGap
import Mixing
import MixLine
import MixRecover
import LocalCert
import LocalGapRule
import DualRepair
import AugCert
import BitFrame
import PolarRows
import ColumnRadius
import LaplaceShape
import LaplaceMass
import LaplaceFail
import LaplaceLine
import LaplaceRepair
import WidthCap
import WidthEvent
import WidthScale
import WidthRecovery
import MaxGap
import LoopProx
import ColumnBound
import MergeSupport
import SoftClip
import ExactAtom
import AtomTail
import RowDisk
import RowPair
import RowWitness
import OrderOne
import TinyWindow
import SharpSupport
import ShiftPanel
import SpikeLaw
import SpikeLimit
import ReflectionGap
import MedianBound
import MedianRate
import MedianSharp
import MedianBreak
import MedianForward
import LocalCases
import LocalTies
import LocalWorlds
import JointLocal
import JointSensor
import JointBasis
import NeighborMass
import NeighborNorm
import NeighborBridge
import ProjectionBound
import JointPrice
open Lean Elab Command
namespace Confirm5
theorem codec0 {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] (d : Pullback.Codec E H) : (Pullback.short d) ↔ Pullback.orth d := Pullback.equivalent d
theorem codec1 {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] (d : Pullback.Codec E H) : (Pullback.short d) ↔ Pullback.least d := Pullback.distance d
theorem codec2 {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] (d : Pullback.Codec E H) : (Pullback.short d) ↔ RealSpace.Firm (Pullback.P d) := Pullback.contract d
theorem codec3 {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] (d : Pullback.Codec E H) : (Pullback.short d) ↔ Pullback.firmAll d := Pullback.allFirm d
theorem codec4 {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] (d : Pullback.Codec E H) : (Pullback.short d) ↔ Pullback.lipAll d := Pullback.allLip d
theorem codec5 {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] (d : Pullback.Codec E H) : (Pullback.uniform d) ↔ Pullback.ratio d := Pullback.isotropy d
theorem codec6 {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] (d : Pullback.Codec E H) : (Pullback.uniform d) ↔ Pullback.restricted d := Pullback.subsystem d
theorem codec7 {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] (d : Pullback.Codec E H) : (Pullback.nativeLip d) ↔ Pullback.scaledAdjoint d := Pullback.characterization d
theorem codec8 {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] (d : Pullback.Codec E H) : (Pullback.nativeLip d) ↔ Pullback.bound d := Pullback.product d
theorem codec9 {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] (d : Pullback.Codec E H) : (Pullback.nativeLip d) ↔ Pullback.probeTest d := Pullback.sharp d
theorem codec10 {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] (d : Pullback.Codec E H) : (Pullback.nativeLip d) ↔ Pullback.nativeFirm d := Pullback.allNative d
theorem codec11 {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] (d : Pullback.Codec E H) : (Pullback.bound d) → Pullback.short d := Pullback.boundShort d
theorem codec12 {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] (d : Pullback.Codec E H) : (Pullback.bound d) → Pullback.uniform d := Pullback.tight d
theorem codec13 {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] (d : Pullback.Codec E H) : (Pullback.short d ∧ Pullback.uniform d) → Pullback.nativeLip d := (Pullback.metric d).mpr
theorem dualBudget0 {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F] (A : (I → ℝ) →L[ℝ] F) (k : ℕ) (r : ℝ) (_p : 0 ≤ r) : (RangeCert.ratio A k r) ↔ RangeCert.signs A k r := RangeCert.equivalent A k r _p
theorem dualBudget1 {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F] (A : (I → ℝ) →L[ℝ] F) (k : ℕ) (r : ℝ) (_p : 0 ≤ r) : (RangeCert.ratio A k r) ↔ RangeCert.cube A k r := RangeCert.box A k r _p
theorem dualBudget2 {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F] (A : (I → ℝ) →L[ℝ] F) (k : ℕ) (r : ℝ) (_p : 0 ≤ r) : (RangeCert.ratio A k r) ↔ RangeCert.compare A k r := RangeCert.weighted A k r
theorem dualBudget3 {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F] (A : (I → ℝ) →L[ℝ] F) (k : ℕ) (r : ℝ) (_p : 0 ≤ r) : (RangeCert.ratio A k r) → GaugeLaw.allRatio A k r := GaugeLaw.universal A k r _p
theorem dualBudget4 {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F] (A : (I → ℝ) →L[ℝ] F) (k : ℕ) (r : ℝ) (_p : 0 ≤ r) : (GaugeLaw.allRatio A k r) → GaugeLaw.allCost A k r := GaugeLaw.recover A k r
theorem dualBudget5 {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F] (A : (I → ℝ) →L[ℝ] F) (k : ℕ) (r : ℝ) (_p : 0 ≤ r) : (GaugeLaw.allCost A k r) → RangeCert.ratio A k r := GaugeLaw.returnCost A k r
theorem ties0 {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F] (A : (I → ℝ) →L[ℝ] F) (k : ℕ) : (WeakSpark.shortest A k) ↔ WeakSpark.limit A k := WeakSpark.criterion A k
theorem ties1 {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F] (A : (I → ℝ) →L[ℝ] F) (k : ℕ) : (WeakSpark.shortest A k) ↔ WeakSpark.unequal A k := WeakSpark.hamming A k
theorem ties2 {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F] (A : (I → ℝ) →L[ℝ] F) (k : ℕ) : (RangeCert.rsp A k) → RangeCert.uniform A k := WeakSpark.singleton A k
theorem ties3 {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F] (A : (I → ℝ) →L[ℝ] F) (k : ℕ) : (RangeCert.uniform A k) → WeakSpark.strictBox A k := WeakSpark.anyValue A k
theorem ties4 {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F] (A : (I → ℝ) →L[ℝ] F) (k : ℕ) : (WeakSpark.strictBox A k) → RangeCert.rsp A k := WeakSpark.recover A k
theorem ties5 {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F] (A : (I → ℝ) →L[ℝ] F) (k : ℕ) : (RangeCert.rsp A k) → GaugeLaw.allBudget A k := GaugeLaw.budget A k
theorem ties6 {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F] (A : (I → ℝ) →L[ℝ] F) (k : ℕ) : (GaugeLaw.allBudget A k) → GaugeLaw.allUnique A k := GaugeLaw.force A k
theorem ties7 {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F] (A : (I → ℝ) →L[ℝ] F) (k : ℕ) : (GaugeLaw.allUnique A k) → RangeCert.rsp A k := GaugeLaw.extract A k
theorem ties8 {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F] (A : (I → ℝ) →L[ℝ] F) (k : ℕ) : (RangeCert.optimal A k) ↔ GaugeLaw.allOptimal A k := GaugeLaw.ties A k
theorem ties9 {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F] (A : (I → ℝ) →L[ℝ] F) (k : ℕ) : (RangeCert.rsp A k) → RangeCert.optimal A k := RangeCert.lower A k
theorem ties10 {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F] (A : (I → ℝ) →L[ℝ] F) (k : ℕ) : (RangeCert.optimal A k) → WeakSpark.limit A k := WeakSpark.minimal A k
theorem tailLaw0 (D : TensorTail.Law → Prop) (_n : TensorTail.symmetric D) (_s : TensorTail.replicate D) : (TensorTail.upper D) → TensorTail.bilateral D := TensorTail.both D _n
theorem tailLaw1 (D : TensorTail.Law → Prop) (_n : TensorTail.symmetric D) (_s : TensorTail.replicate D) : (TensorTail.bilateral D) → TensorTail.prefactor D := TensorTail.weaken D
theorem tailLaw2 (D : TensorTail.Law → Prop) (_n : TensorTail.symmetric D) (_s : TensorTail.replicate D) : (TensorTail.prefactor D) → TensorTail.exponential D := TensorTail.remove D _s
theorem tailLaw3 (D : TensorTail.Law → Prop) (_n : TensorTail.symmetric D) (_s : TensorTail.replicate D) : (TensorTail.exponential D) → TensorTail.upper D := TensorTail.chernoff D
theorem traceDual0 {M N I : Type} [Fintype M] [Fintype N] [LinearOrder I] [Fintype I] (P : SpectralFit.BasisPair I M N) (a : I → ℝ) (s : Finset I) (_h : SpectralFit.shape a) (_d : Rearrange.initialSet s) (c : ℝ) (_p : 0 ≤ c) : (Truncation.budget a s c) → Truncation.support P a s c := Truncation.lower P a s _h c _p
theorem traceDual1 {M N I : Type} [Fintype M] [Fintype N] [LinearOrder I] [Fintype I] (P : SpectralFit.BasisPair I M N) (a : I → ℝ) (s : Finset I) (_h : SpectralFit.shape a) (_d : Rearrange.initialSet s) (c : ℝ) (_p : 0 ≤ c) : (Truncation.support P a s c) → Truncation.oneSided P a s c := Truncation.weaken P a s c
theorem traceDual2 {M N I : Type} [Fintype M] [Fintype N] [LinearOrder I] [Fintype I] (P : SpectralFit.BasisPair I M N) (a : I → ℝ) (s : Finset I) (_h : SpectralFit.shape a) (_d : Rearrange.initialSet s) (c : ℝ) (_p : 0 ≤ c) : (Truncation.oneSided P a s c) → Truncation.budget a s c := Truncation.upper P a s _h _d c
theorem truncate0 {M N I : Type} [Fintype M] [Fintype N] [LinearOrder I] [Fintype I] (P : SpectralFit.BasisPair I M N) (a : I → ℝ) (s : Finset I) (_h : SpectralFit.shape a) (_d : Rearrange.initialSet s) (Q : SpectralFit.BasisPair I M N) (b : I → ℝ) (_l : Truncation.low b s) : (Truncation.best P Q a b s) ↔ Truncation.value P Q a b s := Truncation.optimum P Q a b s _h _d _l
theorem truncate1 {M N I : Type} [Fintype M] [Fintype N] [LinearOrder I] [Fintype I] (P : SpectralFit.BasisPair I M N) (a : I → ℝ) (s : Finset I) (_h : SpectralFit.shape a) (_d : Rearrange.initialSet s) (Q : SpectralFit.BasisPair I M N) (b : I → ℝ) (_l : Truncation.low b s) : (Truncation.value P Q a b s) → Truncation.spectra P Q a b s := Truncation.saturation P Q a b s _h _l
theorem truncate2 {M N I : Type} [Fintype M] [Fintype N] [LinearOrder I] [Fintype I] (P : SpectralFit.BasisPair I M N) (a : I → ℝ) (s : Finset I) (_h : SpectralFit.shape a) (_d : Rearrange.initialSet s) (Q : SpectralFit.BasisPair I M N) (b : I → ℝ) (_l : Truncation.low b s) : (Truncation.spectra P Q a b s) → Truncation.alignedTop P Q a b s := Truncation.equality P Q a b s
theorem truncate3 {M N I : Type} [Fintype M] [Fintype N] [LinearOrder I] [Fintype I] (P : SpectralFit.BasisPair I M N) (a : I → ℝ) (s : Finset I) (_h : SpectralFit.shape a) (_d : Rearrange.initialSet s) (Q : SpectralFit.BasisPair I M N) (b : I → ℝ) (_l : Truncation.low b s) : (Truncation.alignedTop P Q a b s) → Truncation.value P Q a b s := Truncation.distance P Q a b s
theorem halfTest0 (a y : ℝ) (_pa : 0 < a) : (HalfZero.wins a y 0) → HalfZero.tests a y := HalfZero.necessary a y
theorem halfTest1 (a y : ℝ) (_pa : 0 < a) : (HalfZero.tests a y) → abs y ≤ HalfZero.cutoff a := HalfZero.condition a y _pa
theorem halfTest2 (a y : ℝ) (_pa : 0 < a) : (abs y ≤ HalfZero.cutoff a) → HalfZero.wins a y 0 := HalfZero.sufficient a y _pa
theorem halfTest3 (a y : ℝ) (_pa : 0 < a) : (HalfZero.strict a y) → HalfZero.protects a y := HalfZero.guard a y _pa
theorem halfTest4 (a y : ℝ) (_pa : 0 < a) : (HalfZero.protects a y) → abs y < HalfZero.cutoff a := HalfZero.required a y _pa
theorem halfTest5 (a y : ℝ) (_pa : 0 < a) : (abs y < HalfZero.cutoff a) → HalfZero.strict a y := HalfZero.smaller a y _pa
theorem halfTest6 (a y : ℝ) (_pa : 0 < a) : (HalfZero.strict a y) → HalfZero.wins a y 0 := HalfZero.forget a y
theorem hardFit0 {I : Type} [Fintype I] [DecidableEq I] (x y : I → ℝ) (k : ℕ) (_h : k ≤ Fintype.card I) : (HardProjection.selected x y k) → HardProjection.proj x y k := HardProjection.optimum x y k
theorem hardFit1 {I : Type} [Fintype I] [DecidableEq I] (x y : I → ℝ) (k : ℕ) (_h : k ≤ Fintype.card I) : (HardProjection.proj x y k) → HardProjection.selected x y k := HardProjection.converse x y k _h
theorem hardFit2 {I : Type} [Fintype I] [DecidableEq I] (x y : I → ℝ) (k : ℕ) (_h : k ≤ Fintype.card I) : (HardProjection.selected x y k) ↔ HardProjection.check x y k := HardProjection.criterion x y k
theorem pivots0 {I E : Type} [LinearOrder I] [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset I) (S : Set (I → E)) : (Pivot.stable s S) → Pivot.coordinate s S := Pivot.one s S
theorem pivots1 {I E : Type} [LinearOrder I] [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset I) (S : Set (I → E)) : (Pivot.coordinate s S) → Pivot.stable s S := Pivot.allWithoutCap s S
theorem pivots2 {I E : Type} [LinearOrder I] [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset I) (S : Set (I → E)) : (Pivot.coordinate s S) → Pivot.leaveOut s S := Pivot.erase s S
theorem pivots3 {I E : Type} [LinearOrder I] [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset I) (S : Set (I → E)) : (Pivot.leaveOut s S) → Pivot.coordinate s S := Pivot.recover s S
theorem pivots4 {I E : Type} [LinearOrder I] [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset I) (S : Set (I → E)) : (Pivot.leaveOut s S) → Pivot.pivots s S := Pivot.before s S
theorem pivots5 {I E : Type} [LinearOrder I] [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset I) (S : Set (I → E)) : (Pivot.pivots s S ∧ Pivot.cap s S) → Pivot.stable s S := Pivot.joint s S
theorem kron0 {I J M N : Type} [Fintype M] [Fintype N] [Nonempty I] [Nonempty J] (u : I → SpectralFit.V M) (v : J → SpectralFit.V N) (c : ℝ) (_hu : KroneckerCoh.unit u) (_hv : KroneckerCoh.unit v) : (KroneckerCoh.bound (KroneckerCoh.tensor u v) c) → KroneckerCoh.rowcol u v c := KroneckerCoh.restrict u v c
theorem kron1 {I J M N : Type} [Fintype M] [Fintype N] [Nonempty I] [Nonempty J] (u : I → SpectralFit.V M) (v : J → SpectralFit.V N) (c : ℝ) (_hu : KroneckerCoh.unit u) (_hv : KroneckerCoh.unit v) : (KroneckerCoh.rowcol u v c) → KroneckerCoh.both u v c := KroneckerCoh.separate u v c _hu _hv
theorem kron2 {I J M N : Type} [Fintype M] [Fintype N] [Nonempty I] [Nonempty J] (u : I → SpectralFit.V M) (v : J → SpectralFit.V N) (c : ℝ) (_hu : KroneckerCoh.unit u) (_hv : KroneckerCoh.unit v) : (KroneckerCoh.both u v c) → KroneckerCoh.bound (KroneckerCoh.tensor u v) c := KroneckerCoh.combine u v c _hu _hv
theorem joint0 {I F J K : Type} [Fintype I] [AddCommGroup F] [Module ℝ F] [Nonempty J] [Nonempty K] (A : (I → ℝ) →ₗ[ℝ] F) (k : ℕ) (y : J → F) (v : K → F) (_same : JointSupport.data y = JointSupport.data v) : (JointSupport.unique A k y) → JointSupport.test A k (JointSupport.data y) := JointSupport.necessary A k y
theorem joint1 {I F J K : Type} [Fintype I] [AddCommGroup F] [Module ℝ F] [Nonempty J] [Nonempty K] (A : (I → ℝ) →ₗ[ℝ] F) (k : ℕ) (y : J → F) (v : K → F) (_same : JointSupport.data y = JointSupport.data v) : (JointSupport.test A k (JointSupport.data y)) → JointSupport.unique A k y := JointSupport.sufficient A k y
theorem joint2 {I F J K : Type} [Fintype I] [AddCommGroup F] [Module ℝ F] [Nonempty J] [Nonempty K] (A : (I → ℝ) →ₗ[ℝ] F) (k : ℕ) (y : J → F) (v : K → F) (_same : JointSupport.data y = JointSupport.data v) : (JointSupport.unique A k y) → JointSupport.shared A k y v := JointSupport.together A k y v _same
theorem joint3 {I F J K : Type} [Fintype I] [AddCommGroup F] [Module ℝ F] [Nonempty J] [Nonempty K] (A : (I → ℝ) →ₗ[ℝ] F) (k : ℕ) (y : J → F) (v : K → F) (_same : JointSupport.data y = JointSupport.data v) : (JointSupport.shared A k y v) → JointSupport.unique A k v := JointSupport.extract A k y v
theorem joint4 {I F J K : Type} [Fintype I] [AddCommGroup F] [Module ℝ F] [Nonempty J] [Nonempty K] (A : (I → ℝ) →ₗ[ℝ] F) (k : ℕ) (y : J → F) (v : K → F) (_same : JointSupport.data y = JointSupport.data v) : (JointSupport.unique A k v) → JointSupport.unique A k y := JointSupport.transfer A k v y _same.symm
theorem bernstein0 (n : ℕ) (C : ℝ) : (↑n ≤ C) → CircleGrid.globe n C := CircleGrid.enough n C
theorem bernstein1 (n : ℕ) (C : ℝ) : (CircleGrid.globe n C) → CircleGrid.chord n C := CircleGrid.along n C
theorem bernstein2 (n : ℕ) (C : ℝ) : (CircleGrid.chord n C) → CircleGrid.interior n C := CircleGrid.localBound n C
theorem bernstein3 (n : ℕ) (C : ℝ) : (CircleGrid.interior n C) → CircleGrid.globe n C := CircleGrid.close n C
theorem bernstein4 (n : ℕ) (C : ℝ) : (CircleGrid.globe n C) → ↑n ≤ C := CircleGrid.sharp n C
theorem greedy0 (k : ℕ) (δ : ℝ) (_hk : 0 < k) (_p : 0 ≤ δ) : (δ < 1/Real.sqrt ((k:ℝ)+1)) → Greedy.successive k δ := Greedy.success k δ _p
theorem greedy1 (k : ℕ) (δ : ℝ) (_hk : 0 < k) (_p : 0 ≤ δ) : (Greedy.successive k δ) → Greedy.initial k δ := Greedy.start k δ _hk
theorem greedy2 (k : ℕ) (δ : ℝ) (_hk : 0 < k) (_p : 0 ≤ δ) : (Greedy.initial k δ) → δ < 1/Real.sqrt ((k:ℝ)+1) := Greedy.boundary k δ _hk
theorem probability0 {I F Ω : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] [MeasurableSpace Ω] (A : (I → ℝ) →L[ℝ] F) (k : ℕ) (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] (z : Ω → F) (_mz : Measurable z) : (SmallP.injective A k) → Noise.fit A k := Noise.solve A k
theorem probability1 {I F Ω : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] [MeasurableSpace Ω] (A : (I → ℝ) →L[ℝ] F) (k : ℕ) (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] (z : Ω → F) (_mz : Measurable z) : (Noise.fit A k) → Noise.every A k μ z := Noise.uniform A k μ z
theorem probability2 {I F Ω : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] [MeasurableSpace Ω] (A : (I → ℝ) →L[ℝ] F) (k : ℕ) (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] (z : Ω → F) (_mz : Measurable z) : (Noise.every A k μ z) → Noise.majority A k μ z := Noise.half A k μ z
theorem probability3 {I F Ω : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] [MeasurableSpace Ω] (A : (I → ℝ) →L[ℝ] F) (k : ℕ) (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] (z : Ω → F) (_mz : Measurable z) : (Noise.majority A k μ z) → SmallP.injective A k := Noise.identify A k μ z _mz
theorem bits0 {r m : ℕ} (t : Fin m → BitSystem.Sample r) (δ : ℝ) (_p : 0 < m) : (Orders.RIP (BitSystem.col t) 1 δ) ↔ BitSystem.spread t δ := BitSystem.exactRule t δ _p
theorem bits1 {r m : ℕ} (t : Fin m → BitSystem.Sample r) (δ : ℝ) (_p : 0 < m) : (BitSystem.spread t δ) ↔ BitSystem.agreement t δ := BitSystem.dual t δ
theorem positive0 {E H : Type} [AddCommGroup E] [Module ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (X : E →ₗ[ℝ] H) (Y : H →ₗ[ℝ] H) : (PositivePart.compressed X Y) ↔ PositivePart.localTest X Y := PositivePart.criterion X Y
theorem positive1 {E H : Type} [AddCommGroup E] [Module ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (X : E →ₗ[ℝ] H) (Y : H →ₗ[ℝ] H) : (PositivePart.localTest X Y) → PositivePart.completion X Y := PositivePart.build X Y
theorem positive2 {E H : Type} [AddCommGroup E] [Module ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (X : E →ₗ[ℝ] H) (Y : H →ₗ[ℝ] H) : (PositivePart.completion X Y) → PositivePart.compressed X Y := PositivePart.back X Y
theorem mix0 {J : Type} [Fintype J] (μ : MeasureTheory.Measure (J → ℝ)) : (Mixing.linear μ) ↔ Mixing.avoid μ := Mixing.flat μ
theorem mix1 {J : Type} [Fintype J] (μ : MeasureTheory.Measure (J → ℝ)) : (Mixing.linear μ) → Mixing.keeps μ := Mixing.preserve μ
theorem mix2 {J : Type} [Fintype J] (μ : MeasureTheory.Measure (J → ℝ)) : (Mixing.keeps μ) → Mixing.linear μ := Mixing.single μ
theorem localDual0 {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A : (I → ℝ) →L[ℝ] F) (x : I → ℝ) : (OnePoint.unique A.toLinearMap.toAddMonoidHom x) ↔ LocalCert.strictDual A x := LocalCert.fixed A x
theorem localDual1 {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A : (I → ℝ) →L[ℝ] F) (x : I → ℝ) : (LocalCert.room A x) ↔ LocalCert.strictDual A x := LocalCert.exactRule A x
theorem localDual2 {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A : (I → ℝ) →L[ℝ] F) (x : I → ℝ) : (FibreTest.least A.toLinearMap x) ↔ LocalCert.dual A x 1 := LocalCert.ties A x
theorem localDual3 {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A : (I → ℝ) →L[ℝ] F) (x : I → ℝ) : (OnePoint.unique A.toLinearMap.toAddMonoidHom x) → FibreTest.least A.toLinearMap x := FibreTest.forget A.toLinearMap x
theorem localDual4 {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A : (I → ℝ) →L[ℝ] F) (x : I → ℝ) : (LocalCert.strictDual A x) → DualRepair.approximate A x := DualRepair.necessary A x
theorem localDual5 {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A : (I → ℝ) →L[ℝ] F) (x : I → ℝ) : (DualRepair.good A x ∧ DualRepair.approximate A x) → LocalCert.strictDual A x := DualRepair.combine A x
theorem polar0 {𝕜 H I : Type} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [Fintype I] (u v : I → H) (d : I → ℝ) (s : ℝ) (hu : Orthonormal 𝕜 u) (hv : Orthonormal 𝕜 v) (hd : ∀ i, 0 ≤ d i) (hs : 0 < s) : (PolarRows.best 𝕜 u v d s) ↔ PolarRows.distSq 𝕜 u v d s = ∑ i, (d i - s)^2 := PolarRows.iff_loss u v d s hu hv hd hs
theorem polar1 {𝕜 H I : Type} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [Fintype I] (u v : I → H) (d : I → ℝ) (s : ℝ) (hu : Orthonormal 𝕜 u) (hv : Orthonormal 𝕜 v) (hd : ∀ i, 0 ≤ d i) (hs : 0 < s) : (PolarRows.best 𝕜 u v d s) ↔ PolarRows.agrees u v d := PolarRows.exactRule u v d s hu hv hd hs
theorem polar2 {𝕜 H I : Type} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [Fintype I] (u v : I → H) (d : I → ℝ) (s : ℝ) (hu : Orthonormal 𝕜 u) (hv : Orthonormal 𝕜 v) (hd : ∀ i, 0 ≤ d i) (hs : 0 < s) : (PolarRows.colBest 𝕜 u v d (fun _ => s)) ↔ PolarRows.agrees u v d := PolarRows.column (𝕜 := 𝕜) u v d (fun _ => s) hu.norm_eq_one hv.norm_eq_one hd (fun _ => hs)
theorem maxGap0 {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (X Y : Ω → ℝ) (ix : MeasureTheory.Integrable X μ) (iy : MeasureTheory.Integrable Y μ) (zx : (∫ w, X w ∂μ) = 0) (_zy : (∫ w, Y w ∂μ) = 0) : (MaxGap.scaled μ X Y) ↔ MaxGap.peak μ X Y = 0 := MaxGap.tests μ X Y ix iy zx
theorem maxGap1 {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (X Y : Ω → ℝ) (ix : MeasureTheory.Integrable X μ) (iy : MeasureTheory.Integrable Y μ) (zx : (∫ w, X w ∂μ) = 0) (_zy : (∫ w, Y w ∂μ) = 0) : (MaxGap.peak μ X Y = 0) ↔ Filter.EventuallyEq (MeasureTheory.ae μ) X Y := MaxGap.equality μ X Y ix iy zx _zy
theorem atoms0 {Ω E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A : Ω → E →L[ℝ] F) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] [Fintype Ω] [Nonempty Ω] [MeasurableSingletonClass Ω] (_mass : ∀ i, 0 < μ.real {i}) : (ExactAtom.bound A μ) → ExactAtom.slack A μ := ExactAtom.force A μ
theorem atoms1 {Ω E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A : Ω → E →L[ℝ] F) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] [Fintype Ω] [Nonempty Ω] [MeasurableSingletonClass Ω] (_mass : ∀ i, 0 < μ.real {i}) : (ExactAtom.slack A μ) → ExactAtom.point A := ExactAtom.need A μ
theorem atoms2 {Ω E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A : Ω → E →L[ℝ] F) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] [Fintype Ω] [Nonempty Ω] [MeasurableSingletonClass Ω] (_mass : ∀ i, 0 < μ.real {i}) : (ExactAtom.point A) ↔ ExactAtom.common A := ExactAtom.collapse A
theorem atoms3 {Ω E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A : Ω → E →L[ℝ] F) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ] [Fintype Ω] [Nonempty Ω] [MeasurableSingletonClass Ω] (_mass : ∀ i, 0 < μ.real {i}) : (ExactAtom.common A) → ExactAtom.bound A μ := ExactAtom.uniform A μ _mass
theorem columns0 {I E 𝕜 : Type} [Fintype I] [DecidableEq I] [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] (A : (I → 𝕜) →ₗ[𝕜] E) (b : ℝ) (_p : 0 ≤ b) : (ColumnBound.ball A b) → ColumnBound.axis A b := ColumnBound.inspect A b
theorem columns1 {I E 𝕜 : Type} [Fintype I] [DecidableEq I] [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] (A : (I → 𝕜) →ₗ[𝕜] E) (b : ℝ) (_p : 0 ≤ b) : (ColumnBound.axis A b) → ColumnBound.test A b := ColumnBound.radial A b
theorem columns2 {I E 𝕜 : Type} [Fintype I] [DecidableEq I] [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] (A : (I → 𝕜) →ₗ[𝕜] E) (b : ℝ) (_p : 0 ≤ b) : (ColumnBound.test A b) → ColumnBound.ball A b := ColumnBound.scale A b _p
theorem merge0 {I E : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [Nontrivial E] (a : I → E) (W T : Finset I) : (MergeSupport.safe a W T) → MergeSupport.covers a W T := MergeSupport.necessary a W T
theorem merge1 {I E : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [Nontrivial E] (a : I → E) (W T : Finset I) : (MergeSupport.covers a W T) → MergeSupport.safe a W T := MergeSupport.sufficient a W T
theorem rows0 {I : Type} [Fintype I] [DecidableEq I] (d : I → ℂ) (r : I → ℝ) (_p : ∀ i, 0 ≤ r i) : (RowDisk.robust d r) → RowDisk.twoOnly d r := RowDisk.test d r
theorem rows1 {I : Type} [Fintype I] [DecidableEq I] (d : I → ℂ) (r : I → ℝ) (_p : ∀ i, 0 ≤ r i) : (RowDisk.twoOnly d r) → RowDisk.cassini d r := RowDisk.necessary d r _p
theorem rows2 {I : Type} [Fintype I] [DecidableEq I] (d : I → ℂ) (r : I → ℝ) (_p : ∀ i, 0 ≤ r i) : (RowDisk.cassini d r) → RowDisk.robust d r := RowDisk.force d r
theorem sharp0 {I : Type} [Fintype I] (A : (I → ℂ) →+ (I → ℂ)) : (SharpSupport.uncertainty A) → SharpSupport.sample A := SharpSupport.erase A
theorem sharp1 {I : Type} [Fintype I] (A : (I → ℂ) →+ (I → ℂ)) : (SharpSupport.sample A) → SharpSupport.uncertainty A := SharpSupport.reverse A
theorem sharp2 {I : Type} [Fintype I] (A : (I → ℂ) →+ (I → ℂ)) : (SharpSupport.sample A) → SharpSupport.separate A := SharpSupport.diff A
theorem sharp3 {I : Type} [Fintype I] (A : (I → ℂ) →+ (I → ℂ)) : (SharpSupport.separate A) → SharpSupport.sample A := SharpSupport.restrict A
theorem shifting0 (q r : ℕ) (_p : 0 < r) (_q : 0 < q) : (ShiftPanel.three q r) → ShiftPanel.cut q r := ShiftPanel.binary q r
theorem shifting1 (q r : ℕ) (_p : 0 < r) (_q : 0 < q) : (ShiftPanel.cut q r) → q ≤ 3*r := ShiftPanel.sharp q r _p
theorem shifting2 (q r : ℕ) (_p : 0 < r) (_q : 0 < q) : (q ≤ 3*r) → ShiftPanel.flat q r := ShiftPanel.mid q r
theorem shifting3 (q r : ℕ) (_p : 0 < r) (_q : 0 < q) : (ShiftPanel.flat q r) → ShiftPanel.three q r := ShiftPanel.full q r
theorem median0 (s k : ℕ) (_hk : k ≤ s) (B : ℝ) (_p : 0 ≤ B) : (MedianBound.all s k B) → MedianBound.binary s k B := MedianBound.focus s k B
theorem median1 (s k : ℕ) (_hk : k ≤ s) (B : ℝ) (_p : 0 ≤ B) : (MedianBound.binary s k B) → MedianBound.limit s k B := MedianBound.sharp s k _hk B
theorem median2 (s k : ℕ) (_hk : k ≤ s) (B : ℝ) (_p : 0 ≤ B) : (MedianBound.limit s k B) → MedianBound.all s k B := MedianBound.recover s k _hk B _p
theorem neighborhood0 {I J : Type} [DecidableEq I] [Fintype J] [DecidableEq J] (f : I → Finset J) (k : ℕ) (b : ℝ) : (NeighborMass.expands f k b) → NeighborMass.weighted f k b := NeighborMass.lift f k b
theorem neighborhood1 {I J : Type} [DecidableEq I] [Fintype J] [DecidableEq J] (f : I → Finset J) (k : ℕ) (b : ℝ) : (NeighborMass.weighted f k b) → NeighborMass.expands f k b := NeighborMass.count f k b
theorem residual0 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (V : Submodule ℝ H) (z p : H) (m : ℝ) (_fit : ProjectionBound.fitted V z p) (_pos : 0<m) : (ProjectionBound.all V z m) → m ≤ ‖z-p‖^2 := ProjectionBound.evaluate V z p m _fit
theorem residual1 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (V : Submodule ℝ H) (z p : H) (m : ℝ) (_fit : ProjectionBound.fitted V z p) (_pos : 0<m) : (m ≤ ‖z-p‖^2) → ProjectionBound.cert V z m := ProjectionBound.exhibit V z p m _fit _pos
theorem residual2 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (V : Submodule ℝ H) (z p : H) (m : ℝ) (_fit : ProjectionBound.fitted V z p) (_pos : 0<m) : (ProjectionBound.cert V z m) → ProjectionBound.all V z m := ProjectionBound.test V z m
end Confirm5
run_cmd do
  for name in [`PatchMetric.adjoint,`PatchMetric.count,`PatchMetric.left,`PatchMetric.exact,`PatchMetric.gap,`PatchMetric.shrink,`PatchMetric.preserve,`PatchMetric.witness,`PatchMetric.fails,`Pullback.onRange,`Pullback.vanish,`Pullback.shortOrth,`Pullback.leastOrth,`Pullback.orthLeast,`Pullback.projection,`Pullback.projected,`Pullback.stable,`Pullback.firm,`Pullback.averaged,`Pullback.firmToLip,`Pullback.probeLip,`Pullback.necessary,`Pullback.equivalent,`Pullback.distance,`Pullback.contract,`Pullback.allFirm,`Pullback.allLip,`Pullback.liftsFirm,`Pullback.liftsLip,`Pullback.test,`Pullback.testBound,`Pullback.tests,`Pullback.uniformRatio,`Pullback.ratioUniform,`Pullback.tight,`Pullback.boundShort,`Pullback.native,`Pullback.genuine,`Pullback.fromRange,`Pullback.metric,`Pullback.product,`Pullback.sharp,`Pullback.allNative,`Pullback.isotropy,`Pullback.subsystem,`MetricCases.sq,`MetricCases.cube,`MetricCases.step1,`MetricCases.step2,`MetricCases.exactly,`GaussianTest.center,`GaussianTest.oneSide,`GaussianTest.otherSide,`GaussianTest.demand,`GaussianTest.cap,`GaussianTest.inverse,`GaussianTest.fails,`GaussianTest.reduceScalar,`TailRepair.corr,`TailRepair.forward,`TailRepair.backward,`TailRepair.constants,`TailRepair.quarter,`Pullback.born,`Pullback.lengthSq,`Pullback.back,`Pullback.characterization,`Pullback.fixedScale,`Pullback.available,`Pullback.rebuilt,`Pullback.transfer,`Pullback.noScale,`OneColumn.compress,`OneColumn.scalar,`OneColumn.minimizer,`OneColumn.zero,`OneColumn.fixed,`OneColumn.uniqueSupport,`OneColumn.realized,`RangeCert.factor,`RangeCert.bounded,`RangeCert.extend,`RangeCert.full,`RangeCert.valid,`RangeCert.opposite,`RangeCert.vertices,`RangeCert.toRatio,`RangeCert.equivalent,`RangeCert.box,`RangeCert.massCost,`RangeCert.strict,`RangeCert.shared,`RangeCert.off,`RangeCert.rangeIff,`RangeCert.allSigns,`RangeCert.weighted,`RangeCert.split,`RangeCert.weak,`RangeCert.weakSigns,`RangeCert.lower,`RangeCert.positiveRange,`WeakSpark.positive,`WeakSpark.decompose,`WeakSpark.necessity,`WeakSpark.distinguish,`WeakSpark.conclude,`WeakSpark.criterion,`WeakSpark.remove,`WeakSpark.supportBasis,`WeakSpark.exclude,`WeakSpark.restore,`WeakSpark.raw,`WeakSpark.use,`WeakSpark.activate,`WeakSpark.empty,`WeakSpark.classification,`WeakSpark.strong,`WeakSpark.edge,`WeakSpark.boundary,`CohEdge.one,`CohEdge.share,`CohEdge.threshold,`CohEdge.endpoint,`CohEdge.table,`CohEdge.exampleEdge,`WeakSpark.minimal,`WeakSpark.singleton,`WeakSpark.anyValue,`WeakSpark.recover,`WeakSpark.hamming,`WeakSpark.nonzeroMeasure,`WeakSpark.toSparsest,`WeakSpark.price,`Shifted.counter,`Shifted.low,`Shifted.high,`Shifted.relaxation,`Shifted.pad,`Shifted.repair,`Shifted.iso,`Shifted.cap,`Shifted.fixedVector,`Shifted.basisCounter,`Shifted.onb,`Shifted.projW,`Shifted.concrete,`TensorTail.multiply,`TensorTail.targetProduct,`TensorTail.absolute,`TensorTail.both,`TensorTail.weaken,`TensorTail.chernoff,`TensorTail.tangent,`TensorTail.layer,`TensorTail.tilted,`TensorTail.linearBound,`TensorTail.amplify,`TensorTail.remove,`TensorTail.iffBoth,`TensorTail.iffExp,`TensorTail.skewCenter,`TensorTail.r1,`TensorTail.r2,`TensorTail.noninc,`TensorTail.small,`TensorTail.reflect,`TensorTail.noProduct,`TensorTail.derivative,`TensorTail.longBound,`TensorTail.longOk,`TensorTail.closed,`TensorTail.noFlip,`TensorTail.decreasing,`TensorTail.dM,`TensorTail.dY,`TensorTail.dJ,`TensorTail.capJ,`TensorTail.first,`TensorTail.oneMGF,`TensorTail.negAtom,`TensorTail.negSum,`TensorTail.sym,`TensorTail.copies,`TensorTail.moment,`TensorTail.hoeffding,`TensorTail.twoSided,`TensorTail.thresholds,`TensorTail.symmetricWidth,`Truncation.feasible,`Truncation.energy,`Truncation.same,`Truncation.onAxis,`Truncation.estimate,`Truncation.normRule,`Truncation.paired,`Truncation.lower,`Truncation.weaken,`Truncation.upper,`Truncation.lowerErr,`Truncation.optimum,`Truncation.saturation,`Truncation.equality,`Truncation.distance,`LocalGap.derivatives,`LocalGap.counter,`LocalGap.right,`LocalGap.equivalent,`LocalGap.repair,`LocalGap.interval,`LocalGap.initial,`LocalGap.level,`LocalGap.line,`SupportPeak.denominator,`SupportPeak.product,`SupportPeak.quotient,`SupportPeak.margin,`SupportPeak.separation,`SupportPeak.atZero,`SupportPeak.sharpen,`SupportPeak.first,`SupportPeak.thresholds,`HalfZero.gap,`HalfZero.compare,`HalfZero.trial,`HalfZero.necessary,`HalfZero.condition,`HalfZero.sufficient,`HalfZero.smaller,`HalfZero.guard,`HalfZero.required,`HalfZero.forget,`HalfZero.tied,`HalfZero.localExample,`HalfPaper.coefficient,`HalfPaper.unique,`HalfPaper.endpoint,`HalfPaper.alwaysLocal,`HalfPaper.interior,`HalfFix.bound,`HalfFix.stable,`HalfFix.unique,`HalfFix.necessaryTie,`HalfFix.expand,`HalfComplex.lower,`HalfComplex.collision,`HardProjection.split,`HardProjection.cutError,`HardProjection.compare,`HardProjection.optimum,`HardProjection.converse,`HardProjection.criterion,`HardBoundary.contraction,`HardBoundary.counter,`HardBoundary.noChoice,`HardBoundary.missing,`ExpFamily.size,`ExpFamily.degree,`ExpFamily.two,`ExpFamily.once,`ExpFamily.overlaps,`ExpFamily.many,`ExpFamily.expand,`ExpFamily.less,`ExpFamily.aspect,`ExpFamily.fits,`ExpFamily.sparse,`ExpFamily.high,`ExpFamily.scaled,`ExpFamily.failure,`ExpFamily.noConstant,`ExpFamily.firstPower,`Pivot.positive,`Pivot.shift,`Pivot.peel,`Pivot.combine,`Pivot.one,`Pivot.erase,`Pivot.before,`Pivot.allWithoutCap,`Pivot.recover,`Pivot.joint,`PivotCases.lower,`PivotCases.uniform,`PivotCases.fails,`PivotCases.missing,`PivotCases.explicit,`PivotCases.cannotBound,`PivotCases.axesOk,`PivotCases.axesBig,`PivotCases.noPivot,`PivotCases.smaller,`PivotCases.entails,`PivotCases.exactly,`DegreeLog.distinct,`DegreeLog.counting,`DegreeLog.repair,`DegreeLog.singleton,`DegreeLog.noLower,`PowerLocal.tangent,`PowerLocal.part,`PowerLocal.drop,`PowerLocal.independent,`PowerLocal.cardinal,`PowerEdge.generalPosition,`PowerEdge.minimizer,`PowerEdge.dense,`PowerEdge.off,`PowerEdge.alternative,`KroneckerCoh.normalized,`KroneckerCoh.restrict,`KroneckerCoh.separate,`KroneckerCoh.combine,`KroneckerCoh.maximum,`Paper5.upper,`Paper5.total0,`Paper5.perPaper0,`Paper5.lower0,`Paper5.total1,`Paper5.perPaper1,`Paper5.lower1,`Paper5.total2,`Paper5.perPaper2,`Paper5.lower2,`Paper5.total3,`Paper5.perPaper3,`Paper5.lower3,`Paper5.total4,`Paper5.perPaper4,`Paper5.lower4,`Paper5.total5,`Paper5.perPaper5,`Paper5.lower5,`Paper5.total6,`Paper5.perPaper6,`Paper5.lower6,`Paper5.essential,`Biregular.regular,`Biregular.collision,`Biregular.expansion,`Biregular.edges,`Biregular.impossible,`SplitRight.left,`SplitRight.preserve,`SplitRight.member,`SplitRight.right,`SplitRight.total,`SplitRight.budget,`JointSupport.row_le,`JointSupport.fit_iff,`JointSupport.least,`JointSupport.necessary,`JointSupport.sufficient,`JointSupport.transfer,`JointSupport.supportPort,`JointSupport.supportEq,`JointSupport.readback,`JointSupport.emptyFailure,`JointSupport.together,`JointSupport.extract,`RankInstance.full,`RankInstance.row_iff,`RankInstance.rows,`RankInstance.ranked,`RankInstance.bound,`RankInstance.one,`RankInstance.two,`RankInstance.boundary,`CircleGrid.unit,`CircleGrid.period,`CircleGrid.diff,`CircleGrid.ortho,`CircleGrid.expand,`CircleGrid.tally,`CircleGrid.moment,`CircleGrid.mass,`CircleGrid.derivativeMoment,`CircleGrid.derivative,`CircleGrid.analytic,`CircleGrid.sample,`CircleGrid.boundary,`CircleGrid.disk,`CircleGrid.supremum,`CircleGrid.enough,`CircleGrid.along,`CircleGrid.localBound,`CircleGrid.close,`CircleGrid.mono,`CircleGrid.sharp,`CircleGrid.circle,`CircleGrid.opposite,`CircleGrid.arc,`CircleGrid.periodic,`CircleGrid.nearby,`CircleGrid.parameter,`CircleGrid.grid,`GaugeLaw.linear,`GaugeLaw.count,`GaugeLaw.Good.nonneg,`GaugeLaw.Good.cross,`GaugeLaw.Good.positive,`GaugeLaw.Good.subadd,`GaugeLaw.Good.back,`GaugeLaw.topCross,`GaugeLaw.select,`GaugeLaw.tilt,`GaugeLaw.universal,`GaugeLaw.recover,`GaugeLaw.returnCost,`GaugeLaw.rule,`GaugeLaw.ties,`GaugeLaw.budget,`GaugeLaw.force,`GaugeLaw.extract,`GaugeModel.onto,`GaugeModel.coord,`GaugeModel.kernel,`GaugeModel.nz,`GaugeModel.form,`GaugeModel.homogeneous,`GaugeModel.threshold,`GaugeModel.strictBound,`GaugeModel.last,`GaugeModel.light,`GaugeModel.identify,`GaugeModel.zero,`GaugeModel.model,`GaugeModel.exactly,`SharedRecovery.ident,`SharedRecovery.norm,`SharedRecovery.sign,`SharedRecovery.lowerPowers,`SharedRecovery.weakAtOne,`SharedRecovery.noLoss,`CheckProfiles.check0_0000,`CheckProfiles.check0_0001,`CheckProfiles.check0_0010,`CheckProfiles.check0_0011,`CheckProfiles.check0_0100,`CheckProfiles.check0_0101,`CheckProfiles.check0_0110,`CheckProfiles.check0_0111,`CheckProfiles.check0_1000,`CheckProfiles.check0_1001,`CheckProfiles.check0_1010,`CheckProfiles.check0_1011,`CheckProfiles.check0_1100,`CheckProfiles.check0_1101,`CheckProfiles.check0_1110,`CheckProfiles.check0_1111,`CheckProfiles.check1_000,`CheckProfiles.check1_001,`CheckProfiles.check1_010,`CheckProfiles.check1_011,`CheckProfiles.check1_100,`CheckProfiles.check1_101,`CheckProfiles.check1_110,`CheckProfiles.check1_111,`CheckProfiles.check2_000,`CheckProfiles.check2_001,`CheckProfiles.check2_010,`CheckProfiles.check2_011,`CheckProfiles.check2_100,`CheckProfiles.check2_101,`CheckProfiles.check2_110,`CheckProfiles.check2_111,`CheckProfiles.check3_0000,`CheckProfiles.check3_0001,`CheckProfiles.check3_0010,`CheckProfiles.check3_0011,`CheckProfiles.check3_0100,`CheckProfiles.check3_0101,`CheckProfiles.check3_0110,`CheckProfiles.check3_0111,`CheckProfiles.check3_1000,`CheckProfiles.check3_1001,`CheckProfiles.check3_1010,`CheckProfiles.check3_1011,`CheckProfiles.check3_1100,`CheckProfiles.check3_1101,`CheckProfiles.check3_1110,`CheckProfiles.check3_1111,`FourContexts.characterize,`FourContexts.hit,`FourContexts.necessary,`FourContexts.enough,`FourContexts.criterion,`FourContexts.solves,`FourContexts.charge,`FourContexts.fits,`FourContexts.lower,`FourContexts.attain,`FourContexts.five,`Greedy.identify,`Greedy.compressed,`Greedy.scalar,`Greedy.grouped,`Greedy.outside,`Greedy.gapBound,`Greedy.chooseTrue,`Greedy.original,`Greedy.ortho,`Greedy.reveal,`Greedy.step,`Greedy.path,`GreedyEdge.sq,`GreedyEdge.diagonal,`GreedyEdge.cross,`GreedyEdge.last,`GreedyEdge.goodCor,`GreedyEdge.extraCor,`GreedyEdge.quadratic,`GreedyEdge.estimate,`GreedyEdge.whole,`GreedyEdge.restricted,`GreedyEdge.length,`GreedyEdge.supported,`GreedyEdge.tie,`GreedyEdge.fails,`Greedy.success,`Greedy.start,`Greedy.boundary,`Greedy.paper,`Mesh.small,`Mesh.moment,`Mesh.peak,`Mesh.hits,`Mesh.energy,`Mesh.charge,`Mesh.budget,`Mesh.mean,`Mesh.coordinates,`Mesh.wide,`Mesh.thin,`Mesh.trapped,`Mesh.positive,`Mesh.reversed,`Mesh.wrongDimension,`Mesh.absolute,`Noise.tight,`Noise.overlap,`Noise.chooseApprox,`Noise.solve,`Noise.uniform,`Noise.half,`Noise.scaled,`Noise.identify,`NoiseEdge.chance,`NoiseEdge.decoder,`NoiseEdge.attain,`NoiseEdge.collision,`NoiseEdge.sharp,`NullRisk.force,`NullRisk.worst,`NullRisk.denom,`NullRisk.nonzeroKernel,`NullRisk.common,`BitSystem.twice,`BitSystem.bounded,`BitSystem.power,`BitSystem.diagonal,`BitSystem.orth,`BitSystem.system,`BitSystem.visible,`BitSystem.capacity,`BitSystem.ripTest,`BitSystem.blind,`BitSystem.column,`BitSystem.exactRule,`BitSystem.correlation,`BitSystem.dual,`BitSystem.defeat,`Sampling.series,`Sampling.mgf,`Sampling.joint,`Sampling.mass,`Sampling.pay,`Sampling.rate,`Sampling.price,`Sampling.length,`Sampling.missed,`Sampling.bound,`Sampling.repair,`PositivePart.criterion,`PositivePart.sufficient,`PositivePart.square,`PositivePart.sandwich,`PositivePart.block,`PositivePart.extend,`PositivePart.build,`PositivePart.back,`PositivePart.bounds,`PositivePart.fixes,`PositivePart.sees,`PositivePart.hidden,`PositivePart.repair,`PositivePart.exampleGap,`Mixing.flat,`Mixing.continuous,`Mixing.active,`Mixing.eq,`Mixing.subset,`Mixing.preserve,`Mixing.single,`Mixing.measurableLine,`Mixing.coeff,`Mixing.slope,`Mixing.singular,`Mixing.recover,`Mixing.restore,`Mixing.common,`LocalCert.nonneg,`LocalCert.extend,`LocalCert.reduce,`LocalCert.normalize,`LocalCert.compact,`LocalCert.close,`LocalCert.exactRule,`LocalCert.fixed,`LocalCert.ties,`DualRepair.cs,`DualRepair.correct,`DualRepair.annihilate,`DualRepair.full,`DualRepair.exactBound,`DualRepair.enough,`DualRepair.paper,`DualRepair.necessary,`DualRepair.combine,`DualRepair.energySum,`DualRepair.energyPositive,`DualRepair.signed,`DualRepair.augmented,`DualRepair.paperAug,`BitSystem.frame,`BitSystem.impossible,`BitSystem.shared,`PolarRows.size,`PolarRows.gap,`PolarRows.valid,`PolarRows.wrong,`PolarRows.counter,`PolarRows.normalize,`PolarRows.split,`PolarRows.polar,`PolarRows.equal,`PolarRows.iff_loss,`PolarRows.exactRule,`PolarRows.flip,`PolarRows.unique,`PolarRows.wrongRadius,`PolarRows.target,`PolarRows.scalarFailure,`PolarRows.colGap,`PolarRows.column,`LaplaceGap.sq,`LaplaceGap.pos,`LaplaceGap.one,`LaplaceGap.ceiling,`LaplaceGap.bottom,`LaplaceGap.upper,`LaplaceGap.continuousRadius,`LaplaceGap.rootDeriv,`LaplaceGap.radiusDeriv,`LaplaceGap.first,`LaplaceGap.next,`LaplaceGap.smooth,`LaplaceGap.tangent,`LaplaceGap.convex,`LaplaceGap.localBound,`LaplaceGap.smallExp,`LaplaceGap.half,`LaplaceGap.segment,`LaplaceGap.gaussian,`LaplaceGap.lower,`LaplaceGap.atZero,`LaplaceGap.conditions,`LaplaceGap.denominator,`LaplaceGap.factor,`LaplaceGap.claim,`LaplaceGap.both,`LaplaceGap.rescale,`LaplaceLine.derivative,`LaplaceLine.lower,`LaplaceLine.along,`LaplaceLine.beyond,`LaplaceLine.tail,`LaplaceLine.inside,`LaplaceLine.side,`LaplaceLine.twoSides,`WidthCap.space,`WidthCap.bounded,`WidthCap.large,`WidthCap.impossible,`WidthCap.near,`WidthCap.cap,`WidthCap.failure,`WidthCap.threshold,`WidthCap.exponent,`WidthCap.choose,`WidthCap.same,`WidthCap.incompatible,`WidthCap.miss,`WidthCap.dim,`WidthCap.sparse,`WidthCap.recovery,`MaxGap.equality,`MaxGap.tests,`MaxGap.pair,`MaxGap.row,`LoopProx.regular,`LoopProx.coincide,`LoopProx.prox,`LoopProx.run,`LoopProx.drift,`LoopProx.gap,`LoopProx.alternative,`LoopProx.stable,`ColumnBound.unit,`ColumnBound.radial,`ColumnBound.bound,`ColumnBound.scale,`ColumnBound.inspect,`ColumnBound.common,`MergeSupport.sufficient,`MergeSupport.necessary,`MergeSupport.common,`MergeSupport.separate,`SoftClip.relation,`SoftClip.common,`SoftClip.outside,`SoftClip.improvement,`ExactAtom.parallel,`ExactAtom.escape,`ExactAtom.collapse,`ExactAtom.rank,`ExactAtom.force,`ExactAtom.zero,`ExactAtom.need,`ExactAtom.uniform,`ExactAtom.iff_common,`ExactAtom.impossible,`ExactAtom.signPair,`ExactAtom.repair,`RowDisk.estimate,`RowDisk.peak,`RowDisk.common,`RowDisk.test,`RowDisk.force,`RowDisk.diag,`RowDisk.necessary,`OrderOne.singleton,`OrderOne.optimum,`OrderOne.dantzig,`OrderOne.violation,`OrderOne.noSelector,`TinyWindow.boundary,`TinyWindow.first,`TinyWindow.second,`TinyWindow.collision,`SharpSupport.zero,`SharpSupport.erase,`SharpSupport.reverse,`SharpSupport.diff,`SharpSupport.restrict,`SharpSupport.common,`ShiftPanel.remainder,`ShiftPanel.scalar,`ShiftPanel.mid,`ShiftPanel.full,`ShiftPanel.binary,`ShiftPanel.sharp,`ShiftPanel.common,`SpikeLaw.mass,`SpikeLaw.signed,`SpikeLaw.first,`SpikeLaw.variance,`SpikeLaw.fourth,`SpikeLaw.normalize,`SpikeLaw.many,`SpikeLaw.chance,`SpikeLaw.upper,`SpikeLaw.vanish,`SpikeLaw.fail,`ReflectionGap.firm,`ReflectionGap.shrinks,`ReflectionGap.reverse,`MedianBound.majority,`MedianBound.inside,`MedianBound.tail,`MedianBound.same,`MedianBound.fibre,`MedianBound.error,`MedianBound.necessaryBest,`MedianBound.focus,`MedianBound.recover,`MedianBound.attain,`MedianBound.sharp,`MedianBound.gap,`MedianBound.criterion,`MedianBound.family,`MedianBound.witness,`MedianBound.split,`MedianBound.common,`LocalCases.se,`LocalCases.sb,`LocalCases.at0,`LocalCases.at1,`LocalCases.coord,`LocalCases.gram,`LocalCases.poor,`LocalCases.kernel,`LocalCases.uniqueSmall,`LocalCases.weak,`LocalCases.notWeak,`LocalCases.noApprox,`LocalCases.bothBad,`LocalCases.okBoth,`LocalCases.notBoth,`LocalCases.approxBoth,`LocalCases.noGram,`LocalCases.weakOfStrict,`LocalCases.legal,`LocalCases.far,`LocalCases.closeBy,`LocalCases.row0000,`LocalCases.row0010,`LocalCases.row0100,`LocalCases.row0110,`LocalCases.row0111,`LocalCases.row1000,`LocalCases.row1010,`LocalCases.row1111,`LocalCases.exactly,`JointLocal.universal,`JointLocal.allLeast,`JointLocal.enough,`JointLocal.sy,`JointLocal.hy,`JointLocal.vanishes,`JointLocal.same,`JointLocal.full,`JointLocal.weak,`JointLocal.inject,`JointLocal.target,`JointLocal.gram,`JointLocal.badGram,`JointLocal.missGlobal,`JointLocal.missGram,`JointLocal.criterion,`JointLocal.pair,`NeighborMass.count,`NeighborMass.lift,`NeighborMass.total,`NeighborMass.upper,`NeighborMass.charged,`NeighborMass.rip,`NeighborMass.common,`NeighborMass.recover,`ProjectionBound.evaluate,`ProjectionBound.exhibit,`ProjectionBound.test,`ProjectionBound.minimize,`ProjectionBound.strong,`ProjectionBound.common,`ProjectionBound.lower,`JointLocal.minimum,`JointLocal.unique,`JointLocal.price,`Confirm5.codec0,`Confirm5.codec1,`Confirm5.codec2,`Confirm5.codec3,`Confirm5.codec4,`Confirm5.codec5,`Confirm5.codec6,`Confirm5.codec7,`Confirm5.codec8,`Confirm5.codec9,`Confirm5.codec10,`Confirm5.codec11,`Confirm5.codec12,`Confirm5.codec13,`Confirm5.dualBudget0,`Confirm5.dualBudget1,`Confirm5.dualBudget2,`Confirm5.dualBudget3,`Confirm5.dualBudget4,`Confirm5.dualBudget5,`Confirm5.ties0,`Confirm5.ties1,`Confirm5.ties2,`Confirm5.ties3,`Confirm5.ties4,`Confirm5.ties5,`Confirm5.ties6,`Confirm5.ties7,`Confirm5.ties8,`Confirm5.ties9,`Confirm5.ties10,`Confirm5.tailLaw0,`Confirm5.tailLaw1,`Confirm5.tailLaw2,`Confirm5.tailLaw3,`Confirm5.traceDual0,`Confirm5.traceDual1,`Confirm5.traceDual2,`Confirm5.truncate0,`Confirm5.truncate1,`Confirm5.truncate2,`Confirm5.truncate3,`Confirm5.halfTest0,`Confirm5.halfTest1,`Confirm5.halfTest2,`Confirm5.halfTest3,`Confirm5.halfTest4,`Confirm5.halfTest5,`Confirm5.halfTest6,`Confirm5.hardFit0,`Confirm5.hardFit1,`Confirm5.hardFit2,`Confirm5.pivots0,`Confirm5.pivots1,`Confirm5.pivots2,`Confirm5.pivots3,`Confirm5.pivots4,`Confirm5.pivots5,`Confirm5.kron0,`Confirm5.kron1,`Confirm5.kron2,`Confirm5.joint0,`Confirm5.joint1,`Confirm5.joint2,`Confirm5.joint3,`Confirm5.joint4,`Confirm5.bernstein0,`Confirm5.bernstein1,`Confirm5.bernstein2,`Confirm5.bernstein3,`Confirm5.bernstein4,`Confirm5.greedy0,`Confirm5.greedy1,`Confirm5.greedy2,`Confirm5.probability0,`Confirm5.probability1,`Confirm5.probability2,`Confirm5.probability3,`Confirm5.bits0,`Confirm5.bits1,`Confirm5.positive0,`Confirm5.positive1,`Confirm5.positive2,`Confirm5.mix0,`Confirm5.mix1,`Confirm5.mix2,`Confirm5.localDual0,`Confirm5.localDual1,`Confirm5.localDual2,`Confirm5.localDual3,`Confirm5.localDual4,`Confirm5.localDual5,`Confirm5.polar0,`Confirm5.polar1,`Confirm5.polar2,`Confirm5.maxGap0,`Confirm5.maxGap1,`Confirm5.atoms0,`Confirm5.atoms1,`Confirm5.atoms2,`Confirm5.atoms3,`Confirm5.columns0,`Confirm5.columns1,`Confirm5.columns2,`Confirm5.merge0,`Confirm5.merge1,`Confirm5.rows0,`Confirm5.rows1,`Confirm5.rows2,`Confirm5.sharp0,`Confirm5.sharp1,`Confirm5.sharp2,`Confirm5.sharp3,`Confirm5.shifting0,`Confirm5.shifting1,`Confirm5.shifting2,`Confirm5.shifting3,`Confirm5.median0,`Confirm5.median1,`Confirm5.median2,`Confirm5.neighborhood0,`Confirm5.neighborhood1,`Confirm5.residual0,`Confirm5.residual1,`Confirm5.residual2] do
    let some (.thmInfo _) := (← getEnv).find? name | throwError "missing theorem {name}"
    let ax ← collectAxioms name
    unless ax.all (fun a => [`propext,`Classical.choice,`Quot.sound].contains a) do
      throwError "unexpected axioms {name} {ax}"
    IO.println s!"VALID {name}"
