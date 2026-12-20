import Cost
import GramCases
namespace Complete
open Atlas Cost Fibres
inductive Group where
  | coherence | rip | upper | orthogonal | lower | strong | minimizers | exactL1 | free | constrained | determined | injective
  deriving DecidableEq
def tag : Atom → Group
  | .coherence => .coherence
  | .pairBound => .coherence
  | .pairSides => .coherence
  | .rip => .rip
  | .twoSides => .rip
  | .upper => .upper
  | .spectral => .upper
  | .orthogonal => .orthogonal
  | .lower => .lower
  | .pairLower => .lower
  | .strong => .strong
  | .competitors => .strong
  | .fraction => .strong
  | .margin => .strong
  | .minimizers => .minimizers
  | .exactL1 => .exactL1
  | .strict => .exactL1
  | .half => .exactL1
  | .tvExact => .exactL1
  | .tvGap => .exactL1
  | .truncated => .exactL1
  | .direction => .exactL1
  | .noDescent => .exactL1
  | .fixedFibre => .exactL1
  | .minimumUnique => .exactL1
  | .free => .free
  | .signedGap => .free
  | .constrained => .constrained
  | .determined => .determined
  | .escape => .determined
  | .signs => .determined
  | .outsideOnly => .determined
  | .injective => .injective
  | .spark => .injective
  | .decoder => .injective
  | .atMostOne => .injective
  | .shortest => .injective
  | .collision => .injective
  | .block => .injective
  | .blockSpark => .injective
  | .blockDecoder => .injective
  | .columns => .injective
  | .onSupport => .injective
variable {n : ℕ} {F : Type} [AddCommGroup F] (p : Model n F)
def member : Group → Prop
  | .coherence => Atlas.coherence p
  | .rip => Atlas.rip p
  | .upper => Atlas.upper p
  | .orthogonal => Atlas.orthogonal p
  | .lower => Atlas.lower p
  | .strong => Atlas.strong p
  | .minimizers => Atlas.minimizers p
  | .exactL1 => Atlas.exactL1 p
  | .free => Atlas.free p
  | .constrained => Atlas.constrained p
  | .determined => Atlas.determined p
  | .injective => Atlas.injective p
theorem reduceAtom (u : Atom) : holds p u ↔ member p (tag u) := by
  cases u with
  | coherence => exact ⟨fun h => h,fun h => h⟩
  | pairBound => exact ⟨fun h => (Atlas.pair p).mpr (h),fun h => (Atlas.pair p).mp (h)⟩
  | pairSides => exact ⟨fun h => (Atlas.pair p).mpr ((Atlas.pairSide p).mpr (h)),fun h => (Atlas.pairSide p).mp ((Atlas.pair p).mp (h))⟩
  | rip => exact ⟨fun h => h,fun h => h⟩
  | twoSides => exact ⟨fun h => (Atlas.both p).mpr (h),fun h => (Atlas.both p).mp (h)⟩
  | upper => exact ⟨fun h => h,fun h => h⟩
  | spectral => exact ⟨fun h => (Atlas.spec p).mpr (h),fun h => (Atlas.spec p).mp (h)⟩
  | orthogonal => exact ⟨fun h => h,fun h => h⟩
  | lower => exact ⟨fun h => h,fun h => h⟩
  | pairLower => exact ⟨fun h => (Atlas.lowerEquiv p).mpr (h),fun h => (Atlas.lowerEquiv p).mp (h)⟩
  | strong => exact ⟨fun h => h,fun h => h⟩
  | competitors => exact ⟨fun h => (Atlas.stability p).mpr (h),fun h => (Atlas.stability p).mp (h)⟩
  | fraction => exact ⟨fun h => (Atlas.ratio p).mpr (h),fun h => (Atlas.ratio p).mp (h)⟩
  | margin => exact ⟨fun h => (Atlas.ratio p).mpr ((Atlas.robustMargin p).mpr (h)),fun h => (Atlas.robustMargin p).mp ((Atlas.ratio p).mp (h))⟩
  | minimizers => exact ⟨fun h => h,fun h => h⟩
  | exactL1 => exact ⟨fun h => h,fun h => h⟩
  | strict => exact ⟨fun h => (Atlas.recovery p).mpr (h),fun h => (Atlas.recovery p).mp (h)⟩
  | half => exact ⟨fun h => (Atlas.recovery p).mpr ((Atlas.mass p).mpr (h)),fun h => (Atlas.mass p).mp ((Atlas.recovery p).mp (h))⟩
  | tvExact => exact ⟨fun h => (Atlas.tv p).mpr (h),fun h => (Atlas.tv p).mp (h)⟩
  | tvGap => exact ⟨fun h => (Atlas.recovery p).mpr ((Atlas.gap p).mpr (h)),fun h => (Atlas.gap p).mp ((Atlas.recovery p).mp (h))⟩
  | truncated => exact ⟨fun h => (Atlas.recovery p).mpr ((Atlas.trunc p).mp (h)),fun h => (Atlas.trunc p).mpr ((Atlas.recovery p).mp (h))⟩
  | direction => exact ⟨fun h => (Atlas.perturb p).mpr (h),fun h => (Atlas.perturb p).mp (h)⟩
  | noDescent => exact ⟨fun h => (Atlas.perturb p).mpr ((Atlas.descent p).mpr (h)),fun h => (Atlas.descent p).mp ((Atlas.perturb p).mp (h))⟩
  | fixedFibre => exact ⟨fun h => (Atlas.perturb p).mpr ((Atlas.descent p).mpr ((Atlas.uniquelyBest p).mpr ((Atlas.fibres p).mp (h)))),fun h => (Atlas.fibres p).mpr ((Atlas.uniquelyBest p).mp ((Atlas.descent p).mp ((Atlas.perturb p).mp (h))))⟩
  | minimumUnique => exact ⟨fun h => (Atlas.perturb p).mpr ((Atlas.descent p).mpr ((Atlas.uniquelyBest p).mpr (h))),fun h => (Atlas.uniquelyBest p).mp ((Atlas.descent p).mp ((Atlas.perturb p).mp (h)))⟩
  | free => exact ⟨fun h => h,fun h => h⟩
  | signedGap => exact ⟨fun h => (Atlas.signed p).mpr (h),fun h => (Atlas.signed p).mp (h)⟩
  | constrained => exact ⟨fun h => h,fun h => h⟩
  | determined => exact ⟨fun h => h,fun h => h⟩
  | escape => exact ⟨fun h => (Atlas.outside p).mpr (h),fun h => (Atlas.outside p).mp (h)⟩
  | signs => exact ⟨fun h => (Atlas.count p).mp (h),fun h => (Atlas.count p).mpr (h)⟩
  | outsideOnly => exact ⟨fun h => (Atlas.outside p).mpr ((Atlas.escaping p).mpr (h)),fun h => (Atlas.escaping p).mp ((Atlas.outside p).mp (h))⟩
  | injective => exact ⟨fun h => h,fun h => h⟩
  | spark => exact ⟨fun h => (Atlas.kernel p).mpr (h),fun h => (Atlas.kernel p).mp (h)⟩
  | decoder => exact ⟨fun h => (Atlas.decode p).mp (h),fun h => (Atlas.decode p).mpr (h)⟩
  | atMostOne => exact ⟨fun h => (Atlas.fibre p).mpr (h),fun h => (Atlas.fibre p).mp (h)⟩
  | shortest => exact ⟨fun h => (Atlas.sparseMin p).mpr (h),fun h => (Atlas.sparseMin p).mp (h)⟩
  | collision => exact ⟨fun h => (Atlas.kernel p).mpr ((Atlas.collide p).mpr (h)),fun h => (Atlas.collide p).mp ((Atlas.kernel p).mp (h))⟩
  | block => exact ⟨fun h => (Atlas.scalarBlock p).mpr (h),fun h => (Atlas.scalarBlock p).mp (h)⟩
  | blockSpark => exact ⟨fun h => (Atlas.scalarBlock p).mpr ((Atlas.bKernel p).mpr (h)),fun h => (Atlas.bKernel p).mp ((Atlas.scalarBlock p).mp (h))⟩
  | blockDecoder => exact ⟨fun h => (Atlas.scalarBlock p).mpr ((Atlas.bDecode p).mp (h)),fun h => (Atlas.bDecode p).mpr ((Atlas.scalarBlock p).mp (h))⟩
  | columns => exact ⟨fun h => (Atlas.kernel p).mpr ((Atlas.independent p).mpr (h)),fun h => (Atlas.independent p).mp ((Atlas.kernel p).mp (h))⟩
  | onSupport => exact ⟨fun h => (Atlas.kernel p).mpr ((Atlas.independent p).mpr ((Atlas.restriction p).mpr (h))),fun h => (Atlas.restriction p).mp ((Atlas.independent p).mp ((Atlas.kernel p).mp (h)))⟩
def reaches : Group → Group → Bool
  | .coherence, .coherence => true
  | .coherence, .rip => true
  | .coherence, .upper => true
  | .coherence, .orthogonal => true
  | .coherence, .lower => false
  | .coherence, .strong => false
  | .coherence, .minimizers => false
  | .coherence, .exactL1 => false
  | .coherence, .free => false
  | .coherence, .constrained => false
  | .coherence, .determined => false
  | .coherence, .injective => false
  | .rip, .coherence => false
  | .rip, .rip => true
  | .rip, .upper => true
  | .rip, .orthogonal => true
  | .rip, .lower => false
  | .rip, .strong => false
  | .rip, .minimizers => false
  | .rip, .exactL1 => false
  | .rip, .free => false
  | .rip, .constrained => false
  | .rip, .determined => false
  | .rip, .injective => false
  | .upper, .coherence => false
  | .upper, .rip => false
  | .upper, .upper => true
  | .upper, .orthogonal => false
  | .upper, .lower => false
  | .upper, .strong => false
  | .upper, .minimizers => false
  | .upper, .exactL1 => false
  | .upper, .free => false
  | .upper, .constrained => false
  | .upper, .determined => false
  | .upper, .injective => false
  | .orthogonal, .coherence => false
  | .orthogonal, .rip => false
  | .orthogonal, .upper => false
  | .orthogonal, .orthogonal => true
  | .orthogonal, .lower => false
  | .orthogonal, .strong => false
  | .orthogonal, .minimizers => false
  | .orthogonal, .exactL1 => false
  | .orthogonal, .free => false
  | .orthogonal, .constrained => false
  | .orthogonal, .determined => false
  | .orthogonal, .injective => false
  | .lower, .coherence => false
  | .lower, .rip => false
  | .lower, .upper => false
  | .lower, .orthogonal => false
  | .lower, .lower => true
  | .lower, .strong => false
  | .lower, .minimizers => false
  | .lower, .exactL1 => false
  | .lower, .free => false
  | .lower, .constrained => false
  | .lower, .determined => false
  | .lower, .injective => false
  | .strong, .coherence => false
  | .strong, .rip => false
  | .strong, .upper => false
  | .strong, .orthogonal => false
  | .strong, .lower => false
  | .strong, .strong => true
  | .strong, .minimizers => true
  | .strong, .exactL1 => true
  | .strong, .free => true
  | .strong, .constrained => true
  | .strong, .determined => false
  | .strong, .injective => true
  | .minimizers, .coherence => false
  | .minimizers, .rip => false
  | .minimizers, .upper => false
  | .minimizers, .orthogonal => false
  | .minimizers, .lower => false
  | .minimizers, .strong => false
  | .minimizers, .minimizers => true
  | .minimizers, .exactL1 => true
  | .minimizers, .free => true
  | .minimizers, .constrained => true
  | .minimizers, .determined => false
  | .minimizers, .injective => true
  | .exactL1, .coherence => false
  | .exactL1, .rip => false
  | .exactL1, .upper => false
  | .exactL1, .orthogonal => false
  | .exactL1, .lower => false
  | .exactL1, .strong => false
  | .exactL1, .minimizers => false
  | .exactL1, .exactL1 => true
  | .exactL1, .free => true
  | .exactL1, .constrained => true
  | .exactL1, .determined => false
  | .exactL1, .injective => true
  | .free, .coherence => false
  | .free, .rip => false
  | .free, .upper => false
  | .free, .orthogonal => false
  | .free, .lower => false
  | .free, .strong => false
  | .free, .minimizers => false
  | .free, .exactL1 => false
  | .free, .free => true
  | .free, .constrained => true
  | .free, .determined => false
  | .free, .injective => false
  | .constrained, .coherence => false
  | .constrained, .rip => false
  | .constrained, .upper => false
  | .constrained, .orthogonal => false
  | .constrained, .lower => false
  | .constrained, .strong => false
  | .constrained, .minimizers => false
  | .constrained, .exactL1 => false
  | .constrained, .free => false
  | .constrained, .constrained => true
  | .constrained, .determined => false
  | .constrained, .injective => false
  | .determined, .coherence => false
  | .determined, .rip => false
  | .determined, .upper => false
  | .determined, .orthogonal => false
  | .determined, .lower => false
  | .determined, .strong => false
  | .determined, .minimizers => false
  | .determined, .exactL1 => false
  | .determined, .free => false
  | .determined, .constrained => true
  | .determined, .determined => true
  | .determined, .injective => true
  | .injective, .coherence => false
  | .injective, .rip => false
  | .injective, .upper => false
  | .injective, .orthogonal => false
  | .injective, .lower => false
  | .injective, .strong => false
  | .injective, .minimizers => false
  | .injective, .exactL1 => false
  | .injective, .free => false
  | .injective, .constrained => false
  | .injective, .determined => false
  | .injective, .injective => true
def impliesAll (s t : Group) :=
  ∀ {m : ℕ} {E : Type} [AddCommGroup E] (q : Model m E), attained q → member q s → member q t
def counter (s t : Group) :=
  ∃ (m : ℕ) (q : Model m (V m)), Continuous q.A ∧
    (∀ (r : ℝ) x, q.A (r • x) = r • q.A x) ∧ member q s ∧ ¬member q t
set_option maxHeartbeats 2000000 in
theorem decidePair (s t : Group) :
    if reaches s t then impliesAll s t else counter s t := by
  cases s <;> cases t
  · change impliesAll .coherence .coherence
    intro m E inst p att h
    exact h
  · change impliesAll .coherence .rip
    intro m E inst p att h
    exact Atlas.many p (h)
  · change impliesAll .coherence .upper
    intro m E inst p att h
    exact Atlas.up p ((Atlas.both p).mp (Atlas.many p (h)))
  · change impliesAll .coherence .orthogonal
    intro m E inst p att h
    exact Atlas.orth p (Atlas.many p (h))
  · change counter .coherence .lower
    have cont : Continuous Lines.identifiable.A := Lines.continuousMap _
    have first : Atlas.coherence Lines.identifiable := Lines.gramGood _ _ _ _ _ _
    refine ⟨_,Lines.identifiable,cont,Lines.scale _,first,?_⟩
    intro last
    exact (Lines.badRank ![1,1,-3] 1 2 (by norm_num) rfl) (last)
  · change counter .coherence .strong
    have cont : Continuous Lines.rankOnly.A := Lines.continuousMap _
    have first : Atlas.coherence Lines.rankOnly := Lines.gramGood _ _ _ _ _ _
    refine ⟨_,Lines.rankOnly,cont,Lines.scale _,first,?_⟩
    intro last
    exact (Lines.rankCollision) (Atlas.exactInj Lines.rankOnly ((Atlas.recovery Lines.rankOnly).mpr (Atlas.stableGap Lines.rankOnly (last))))
  · change counter .coherence .minimizers
    have cont : Continuous Lines.rankOnly.A := Lines.continuousMap _
    have first : Atlas.coherence Lines.rankOnly := Lines.gramGood _ _ _ _ _ _
    refine ⟨_,Lines.rankOnly,cont,Lines.scale _,first,?_⟩
    intro last
    exact (Lines.rankCollision) (Atlas.exactInj Lines.rankOnly (Fibres.minimizerExact Lines.rankOnly (existsOpt Lines.rankOnly cont) (last)))
  · change counter .coherence .exactL1
    have cont : Continuous Lines.rankOnly.A := Lines.continuousMap _
    have first : Atlas.coherence Lines.rankOnly := Lines.gramGood _ _ _ _ _ _
    refine ⟨_,Lines.rankOnly,cont,Lines.scale _,first,?_⟩
    intro last
    exact (Lines.rankCollision) (Atlas.exactInj Lines.rankOnly (last))
  · change counter .coherence .free
    have cont : Continuous Lines.rankOnly.A := Lines.continuousMap _
    have first : Atlas.coherence Lines.rankOnly := Lines.gramGood _ _ _ _ _ _
    refine ⟨_,Lines.rankOnly,cont,Lines.scale _,first,?_⟩
    intro last
    exact (Lines.rankFails) (Atlas.restrict Lines.rankOnly (last))
  · change counter .coherence .constrained
    have cont : Continuous Lines.rankOnly.A := Lines.continuousMap _
    have first : Atlas.coherence Lines.rankOnly := Lines.gramGood _ _ _ _ _ _
    refine ⟨_,Lines.rankOnly,cont,Lines.scale _,first,?_⟩
    intro last
    exact (Lines.rankFails) (last)
  · change counter .coherence .determined
    have cont : Continuous Lines.rankOnly.A := Lines.continuousMap _
    have first : Atlas.coherence Lines.rankOnly := Lines.gramGood _ _ _ _ _ _
    refine ⟨_,Lines.rankOnly,cont,Lines.scale _,first,?_⟩
    intro last
    exact (Lines.rankCollision) (Atlas.signInj Lines.rankOnly ((Atlas.count Lines.rankOnly).mpr (last)))
  · change counter .coherence .injective
    have cont : Continuous Lines.rankOnly.A := Lines.continuousMap _
    have first : Atlas.coherence Lines.rankOnly := Lines.gramGood _ _ _ _ _ _
    refine ⟨_,Lines.rankOnly,cont,Lines.scale _,first,?_⟩
    intro last
    exact (Lines.rankCollision) (last)
  · change counter .rip .coherence
    have cont : Continuous Tables.high.A := continuous_id
    have first : Atlas.rip Tables.high := Tables.goodRip
    refine ⟨_,Tables.high,cont,fun _ _ => rfl,first,?_⟩
    intro last
    exact (Tables.badCoherence) (last)
  · change impliesAll .rip .rip
    intro m E inst p att h
    exact h
  · change impliesAll .rip .upper
    intro m E inst p att h
    exact Atlas.up p ((Atlas.both p).mp (h))
  · change impliesAll .rip .orthogonal
    intro m E inst p att h
    exact Atlas.orth p (h)
  · change counter .rip .lower
    have cont : Continuous Lines.identifiable.A := Lines.continuousMap _
    have first : Atlas.coherence Lines.identifiable := Lines.gramGood _ _ _ _ _ _
    refine ⟨_,Lines.identifiable,cont,Lines.scale _,Atlas.many Lines.identifiable (first),?_⟩
    intro last
    exact (Lines.badRank ![1,1,-3] 1 2 (by norm_num) rfl) (last)
  · change counter .rip .strong
    have cont : Continuous Lines.rankOnly.A := Lines.continuousMap _
    have first : Atlas.coherence Lines.rankOnly := Lines.gramGood _ _ _ _ _ _
    refine ⟨_,Lines.rankOnly,cont,Lines.scale _,Atlas.many Lines.rankOnly (first),?_⟩
    intro last
    exact (Lines.rankCollision) (Atlas.exactInj Lines.rankOnly ((Atlas.recovery Lines.rankOnly).mpr (Atlas.stableGap Lines.rankOnly (last))))
  · change counter .rip .minimizers
    have cont : Continuous Lines.rankOnly.A := Lines.continuousMap _
    have first : Atlas.coherence Lines.rankOnly := Lines.gramGood _ _ _ _ _ _
    refine ⟨_,Lines.rankOnly,cont,Lines.scale _,Atlas.many Lines.rankOnly (first),?_⟩
    intro last
    exact (Lines.rankCollision) (Atlas.exactInj Lines.rankOnly (Fibres.minimizerExact Lines.rankOnly (existsOpt Lines.rankOnly cont) (last)))
  · change counter .rip .exactL1
    have cont : Continuous Lines.rankOnly.A := Lines.continuousMap _
    have first : Atlas.coherence Lines.rankOnly := Lines.gramGood _ _ _ _ _ _
    refine ⟨_,Lines.rankOnly,cont,Lines.scale _,Atlas.many Lines.rankOnly (first),?_⟩
    intro last
    exact (Lines.rankCollision) (Atlas.exactInj Lines.rankOnly (last))
  · change counter .rip .free
    have cont : Continuous Lines.rankOnly.A := Lines.continuousMap _
    have first : Atlas.coherence Lines.rankOnly := Lines.gramGood _ _ _ _ _ _
    refine ⟨_,Lines.rankOnly,cont,Lines.scale _,Atlas.many Lines.rankOnly (first),?_⟩
    intro last
    exact (Lines.rankFails) (Atlas.restrict Lines.rankOnly (last))
  · change counter .rip .constrained
    have cont : Continuous Lines.rankOnly.A := Lines.continuousMap _
    have first : Atlas.coherence Lines.rankOnly := Lines.gramGood _ _ _ _ _ _
    refine ⟨_,Lines.rankOnly,cont,Lines.scale _,Atlas.many Lines.rankOnly (first),?_⟩
    intro last
    exact (Lines.rankFails) (last)
  · change counter .rip .determined
    have cont : Continuous Lines.rankOnly.A := Lines.continuousMap _
    have first : Atlas.coherence Lines.rankOnly := Lines.gramGood _ _ _ _ _ _
    refine ⟨_,Lines.rankOnly,cont,Lines.scale _,Atlas.many Lines.rankOnly (first),?_⟩
    intro last
    exact (Lines.rankCollision) (Atlas.signInj Lines.rankOnly ((Atlas.count Lines.rankOnly).mpr (last)))
  · change counter .rip .injective
    have cont : Continuous Lines.rankOnly.A := Lines.continuousMap _
    have first : Atlas.coherence Lines.rankOnly := Lines.gramGood _ _ _ _ _ _
    refine ⟨_,Lines.rankOnly,cont,Lines.scale _,Atlas.many Lines.rankOnly (first),?_⟩
    intro last
    exact (Lines.rankCollision) (last)
  · change counter .upper .coherence
    have cont : Continuous Tables.high.A := continuous_id
    have first : Atlas.rip Tables.high := Tables.goodRip
    refine ⟨_,Tables.high,cont,fun _ _ => rfl,Atlas.up Tables.high ((Atlas.both Tables.high).mp (first)),?_⟩
    intro last
    exact (Tables.badCoherence) (last)
  · change counter .upper .rip
    have cont : Continuous Tables.negative.A := continuous_id
    have first : Atlas.upper Tables.negative := Tables.upperGood
    refine ⟨_,Tables.negative,cont,fun _ _ => rfl,first,?_⟩
    intro last
    exact (Tables.orthFails) (Atlas.orth Tables.negative (last))
  · change impliesAll .upper .upper
    intro m E inst p att h
    exact h
  · change counter .upper .orthogonal
    have cont : Continuous Tables.negative.A := continuous_id
    have first : Atlas.upper Tables.negative := Tables.upperGood
    refine ⟨_,Tables.negative,cont,fun _ _ => rfl,first,?_⟩
    intro last
    exact (Tables.orthFails) (last)
  · change counter .upper .lower
    have cont : Continuous Lines.identifiable.A := Lines.continuousMap _
    have first : Atlas.coherence Lines.identifiable := Lines.gramGood _ _ _ _ _ _
    refine ⟨_,Lines.identifiable,cont,Lines.scale _,Atlas.up Lines.identifiable ((Atlas.both Lines.identifiable).mp (Atlas.many Lines.identifiable (first))),?_⟩
    intro last
    exact (Lines.badRank ![1,1,-3] 1 2 (by norm_num) rfl) (last)
  · change counter .upper .strong
    have cont : Continuous Lines.rankOnly.A := Lines.continuousMap _
    have first : Atlas.coherence Lines.rankOnly := Lines.gramGood _ _ _ _ _ _
    refine ⟨_,Lines.rankOnly,cont,Lines.scale _,Atlas.up Lines.rankOnly ((Atlas.both Lines.rankOnly).mp (Atlas.many Lines.rankOnly (first))),?_⟩
    intro last
    exact (Lines.rankCollision) (Atlas.exactInj Lines.rankOnly ((Atlas.recovery Lines.rankOnly).mpr (Atlas.stableGap Lines.rankOnly (last))))
  · change counter .upper .minimizers
    have cont : Continuous Lines.rankOnly.A := Lines.continuousMap _
    have first : Atlas.coherence Lines.rankOnly := Lines.gramGood _ _ _ _ _ _
    refine ⟨_,Lines.rankOnly,cont,Lines.scale _,Atlas.up Lines.rankOnly ((Atlas.both Lines.rankOnly).mp (Atlas.many Lines.rankOnly (first))),?_⟩
    intro last
    exact (Lines.rankCollision) (Atlas.exactInj Lines.rankOnly (Fibres.minimizerExact Lines.rankOnly (existsOpt Lines.rankOnly cont) (last)))
  · change counter .upper .exactL1
    have cont : Continuous Lines.rankOnly.A := Lines.continuousMap _
    have first : Atlas.coherence Lines.rankOnly := Lines.gramGood _ _ _ _ _ _
    refine ⟨_,Lines.rankOnly,cont,Lines.scale _,Atlas.up Lines.rankOnly ((Atlas.both Lines.rankOnly).mp (Atlas.many Lines.rankOnly (first))),?_⟩
    intro last
    exact (Lines.rankCollision) (Atlas.exactInj Lines.rankOnly (last))
  · change counter .upper .free
    have cont : Continuous Lines.rankOnly.A := Lines.continuousMap _
    have first : Atlas.coherence Lines.rankOnly := Lines.gramGood _ _ _ _ _ _
    refine ⟨_,Lines.rankOnly,cont,Lines.scale _,Atlas.up Lines.rankOnly ((Atlas.both Lines.rankOnly).mp (Atlas.many Lines.rankOnly (first))),?_⟩
    intro last
    exact (Lines.rankFails) (Atlas.restrict Lines.rankOnly (last))
  · change counter .upper .constrained
    have cont : Continuous Lines.rankOnly.A := Lines.continuousMap _
    have first : Atlas.coherence Lines.rankOnly := Lines.gramGood _ _ _ _ _ _
    refine ⟨_,Lines.rankOnly,cont,Lines.scale _,Atlas.up Lines.rankOnly ((Atlas.both Lines.rankOnly).mp (Atlas.many Lines.rankOnly (first))),?_⟩
    intro last
    exact (Lines.rankFails) (last)
  · change counter .upper .determined
    have cont : Continuous Lines.rankOnly.A := Lines.continuousMap _
    have first : Atlas.coherence Lines.rankOnly := Lines.gramGood _ _ _ _ _ _
    refine ⟨_,Lines.rankOnly,cont,Lines.scale _,Atlas.up Lines.rankOnly ((Atlas.both Lines.rankOnly).mp (Atlas.many Lines.rankOnly (first))),?_⟩
    intro last
    exact (Lines.rankCollision) (Atlas.signInj Lines.rankOnly ((Atlas.count Lines.rankOnly).mpr (last)))
  · change counter .upper .injective
    have cont : Continuous Lines.rankOnly.A := Lines.continuousMap _
    have first : Atlas.coherence Lines.rankOnly := Lines.gramGood _ _ _ _ _ _
    refine ⟨_,Lines.rankOnly,cont,Lines.scale _,Atlas.up Lines.rankOnly ((Atlas.both Lines.rankOnly).mp (Atlas.many Lines.rankOnly (first))),?_⟩
    intro last
    exact (Lines.rankCollision) (last)
  · change counter .orthogonal .coherence
    have cont : Continuous Tables.high.A := continuous_id
    have first : Atlas.rip Tables.high := Tables.goodRip
    refine ⟨_,Tables.high,cont,fun _ _ => rfl,Atlas.orth Tables.high (first),?_⟩
    intro last
    exact (Tables.badCoherence) (last)
  · change counter .orthogonal .rip
    have cont : Continuous Tables.positive.A := continuous_id
    have first : Atlas.orthogonal Tables.positive := Tables.orthGood
    refine ⟨_,Tables.positive,cont,fun _ _ => rfl,first,?_⟩
    intro last
    exact (Tables.upperFails) (Atlas.up Tables.positive ((Atlas.both Tables.positive).mp (last)))
  · change counter .orthogonal .upper
    have cont : Continuous Tables.positive.A := continuous_id
    have first : Atlas.orthogonal Tables.positive := Tables.orthGood
    refine ⟨_,Tables.positive,cont,fun _ _ => rfl,first,?_⟩
    intro last
    exact (Tables.upperFails) (last)
  · change impliesAll .orthogonal .orthogonal
    intro m E inst p att h
    exact h
  · change counter .orthogonal .lower
    have cont : Continuous Lines.identifiable.A := Lines.continuousMap _
    have first : Atlas.coherence Lines.identifiable := Lines.gramGood _ _ _ _ _ _
    refine ⟨_,Lines.identifiable,cont,Lines.scale _,Atlas.orth Lines.identifiable (Atlas.many Lines.identifiable (first)),?_⟩
    intro last
    exact (Lines.badRank ![1,1,-3] 1 2 (by norm_num) rfl) (last)
  · change counter .orthogonal .strong
    have cont : Continuous Lines.rankOnly.A := Lines.continuousMap _
    have first : Atlas.coherence Lines.rankOnly := Lines.gramGood _ _ _ _ _ _
    refine ⟨_,Lines.rankOnly,cont,Lines.scale _,Atlas.orth Lines.rankOnly (Atlas.many Lines.rankOnly (first)),?_⟩
    intro last
    exact (Lines.rankCollision) (Atlas.exactInj Lines.rankOnly ((Atlas.recovery Lines.rankOnly).mpr (Atlas.stableGap Lines.rankOnly (last))))
  · change counter .orthogonal .minimizers
    have cont : Continuous Lines.rankOnly.A := Lines.continuousMap _
    have first : Atlas.coherence Lines.rankOnly := Lines.gramGood _ _ _ _ _ _
    refine ⟨_,Lines.rankOnly,cont,Lines.scale _,Atlas.orth Lines.rankOnly (Atlas.many Lines.rankOnly (first)),?_⟩
    intro last
    exact (Lines.rankCollision) (Atlas.exactInj Lines.rankOnly (Fibres.minimizerExact Lines.rankOnly (existsOpt Lines.rankOnly cont) (last)))
  · change counter .orthogonal .exactL1
    have cont : Continuous Lines.rankOnly.A := Lines.continuousMap _
    have first : Atlas.coherence Lines.rankOnly := Lines.gramGood _ _ _ _ _ _
    refine ⟨_,Lines.rankOnly,cont,Lines.scale _,Atlas.orth Lines.rankOnly (Atlas.many Lines.rankOnly (first)),?_⟩
    intro last
    exact (Lines.rankCollision) (Atlas.exactInj Lines.rankOnly (last))
  · change counter .orthogonal .free
    have cont : Continuous Lines.rankOnly.A := Lines.continuousMap _
    have first : Atlas.coherence Lines.rankOnly := Lines.gramGood _ _ _ _ _ _
    refine ⟨_,Lines.rankOnly,cont,Lines.scale _,Atlas.orth Lines.rankOnly (Atlas.many Lines.rankOnly (first)),?_⟩
    intro last
    exact (Lines.rankFails) (Atlas.restrict Lines.rankOnly (last))
  · change counter .orthogonal .constrained
    have cont : Continuous Lines.rankOnly.A := Lines.continuousMap _
    have first : Atlas.coherence Lines.rankOnly := Lines.gramGood _ _ _ _ _ _
    refine ⟨_,Lines.rankOnly,cont,Lines.scale _,Atlas.orth Lines.rankOnly (Atlas.many Lines.rankOnly (first)),?_⟩
    intro last
    exact (Lines.rankFails) (last)
  · change counter .orthogonal .determined
    have cont : Continuous Lines.rankOnly.A := Lines.continuousMap _
    have first : Atlas.coherence Lines.rankOnly := Lines.gramGood _ _ _ _ _ _
    refine ⟨_,Lines.rankOnly,cont,Lines.scale _,Atlas.orth Lines.rankOnly (Atlas.many Lines.rankOnly (first)),?_⟩
    intro last
    exact (Lines.rankCollision) (Atlas.signInj Lines.rankOnly ((Atlas.count Lines.rankOnly).mpr (last)))
  · change counter .orthogonal .injective
    have cont : Continuous Lines.rankOnly.A := Lines.continuousMap _
    have first : Atlas.coherence Lines.rankOnly := Lines.gramGood _ _ _ _ _ _
    refine ⟨_,Lines.rankOnly,cont,Lines.scale _,Atlas.orth Lines.rankOnly (Atlas.many Lines.rankOnly (first)),?_⟩
    intro last
    exact (Lines.rankCollision) (last)
  · change counter .lower .coherence
    have cont : Continuous Tables.high.A := continuous_id
    have first : Atlas.lower Tables.high := Tables.rank _
    refine ⟨_,Tables.high,cont,fun _ _ => rfl,first,?_⟩
    intro last
    exact (Tables.badCoherence) (last)
  · change counter .lower .rip
    have cont : Continuous Tables.negative.A := continuous_id
    have first : Atlas.lower Tables.negative := Tables.rank _
    refine ⟨_,Tables.negative,cont,fun _ _ => rfl,first,?_⟩
    intro last
    exact (Tables.orthFails) (Atlas.orth Tables.negative (last))
  · change counter .lower .upper
    have cont : Continuous Tables.positive.A := continuous_id
    have first : Atlas.lower Tables.positive := Tables.rank _
    refine ⟨_,Tables.positive,cont,fun _ _ => rfl,first,?_⟩
    intro last
    exact (Tables.upperFails) (last)
  · change counter .lower .orthogonal
    have cont : Continuous Tables.negative.A := continuous_id
    have first : Atlas.lower Tables.negative := Tables.rank _
    refine ⟨_,Tables.negative,cont,fun _ _ => rfl,first,?_⟩
    intro last
    exact (Tables.orthFails) (last)
  · change impliesAll .lower .lower
    intro m E inst p att h
    exact h
  · change counter .lower .strong
    have cont : Continuous Lines.rankOnly.A := Lines.continuousMap _
    have first : Atlas.lower Lines.rankOnly := Lines.rankGood
    refine ⟨_,Lines.rankOnly,cont,Lines.scale _,first,?_⟩
    intro last
    exact (Lines.rankCollision) (Atlas.exactInj Lines.rankOnly ((Atlas.recovery Lines.rankOnly).mpr (Atlas.stableGap Lines.rankOnly (last))))
  · change counter .lower .minimizers
    have cont : Continuous Lines.rankOnly.A := Lines.continuousMap _
    have first : Atlas.lower Lines.rankOnly := Lines.rankGood
    refine ⟨_,Lines.rankOnly,cont,Lines.scale _,first,?_⟩
    intro last
    exact (Lines.rankCollision) (Atlas.exactInj Lines.rankOnly (Fibres.minimizerExact Lines.rankOnly (existsOpt Lines.rankOnly cont) (last)))
  · change counter .lower .exactL1
    have cont : Continuous Lines.rankOnly.A := Lines.continuousMap _
    have first : Atlas.lower Lines.rankOnly := Lines.rankGood
    refine ⟨_,Lines.rankOnly,cont,Lines.scale _,first,?_⟩
    intro last
    exact (Lines.rankCollision) (Atlas.exactInj Lines.rankOnly (last))
  · change counter .lower .free
    have cont : Continuous Lines.rankOnly.A := Lines.continuousMap _
    have first : Atlas.lower Lines.rankOnly := Lines.rankGood
    refine ⟨_,Lines.rankOnly,cont,Lines.scale _,first,?_⟩
    intro last
    exact (Lines.rankFails) (Atlas.restrict Lines.rankOnly (last))
  · change counter .lower .constrained
    have cont : Continuous Lines.rankOnly.A := Lines.continuousMap _
    have first : Atlas.lower Lines.rankOnly := Lines.rankGood
    refine ⟨_,Lines.rankOnly,cont,Lines.scale _,first,?_⟩
    intro last
    exact (Lines.rankFails) (last)
  · change counter .lower .determined
    have cont : Continuous Lines.rankOnly.A := Lines.continuousMap _
    have first : Atlas.lower Lines.rankOnly := Lines.rankGood
    refine ⟨_,Lines.rankOnly,cont,Lines.scale _,first,?_⟩
    intro last
    exact (Lines.rankCollision) (Atlas.signInj Lines.rankOnly ((Atlas.count Lines.rankOnly).mpr (last)))
  · change counter .lower .injective
    have cont : Continuous Lines.rankOnly.A := Lines.continuousMap _
    have first : Atlas.lower Lines.rankOnly := Lines.rankGood
    refine ⟨_,Lines.rankOnly,cont,Lines.scale _,first,?_⟩
    intro last
    exact (Lines.rankCollision) (last)
  · change counter .strong .coherence
    have cont : Continuous Tables.high.A := continuous_id
    have first : Atlas.strong Tables.high := Tables.strong _
    refine ⟨_,Tables.high,cont,fun _ _ => rfl,first,?_⟩
    intro last
    exact (Tables.badCoherence) (last)
  · change counter .strong .rip
    have cont : Continuous Tables.negative.A := continuous_id
    have first : Atlas.strong Tables.negative := Tables.strong _
    refine ⟨_,Tables.negative,cont,fun _ _ => rfl,first,?_⟩
    intro last
    exact (Tables.orthFails) (Atlas.orth Tables.negative (last))
  · change counter .strong .upper
    have cont : Continuous Tables.positive.A := continuous_id
    have first : Atlas.strong Tables.positive := Tables.strong _
    refine ⟨_,Tables.positive,cont,fun _ _ => rfl,first,?_⟩
    intro last
    exact (Tables.upperFails) (last)
  · change counter .strong .orthogonal
    have cont : Continuous Tables.negative.A := continuous_id
    have first : Atlas.strong Tables.negative := Tables.strong _
    refine ⟨_,Tables.negative,cont,fun _ _ => rfl,first,?_⟩
    intro last
    exact (Tables.orthFails) (last)
  · change counter .strong .lower
    have cont : Continuous Lines.equal3.A := Lines.continuousMap _
    have first : Atlas.strong Lines.equal3 := Lines.strongGood
    refine ⟨_,Lines.equal3,cont,Lines.scale _,first,?_⟩
    intro last
    exact (Lines.badRank ![1,1,1] 1 2 (by norm_num) rfl) (last)
  · change impliesAll .strong .strong
    intro m E inst p att h
    exact h
  · change impliesAll .strong .minimizers
    intro m E inst p att h
    exact Atlas.weak p ((Atlas.stability p).mp (h))
  · change impliesAll .strong .exactL1
    intro m E inst p att h
    exact (Atlas.recovery p).mpr (Atlas.stableGap p (h))
  · change impliesAll .strong .free
    intro m E inst p att h
    exact Atlas.positiveTarget p ((Atlas.recovery p).mpr (Atlas.stableGap p (h)))
  · change impliesAll .strong .constrained
    intro m E inst p att h
    exact Atlas.restrict p (Atlas.positiveTarget p ((Atlas.recovery p).mpr (Atlas.stableGap p (h))))
  · change counter .strong .determined
    have cont : Continuous Lines.equal3.A := Lines.continuousMap _
    have first : Atlas.strong Lines.equal3 := Lines.strongGood
    refine ⟨_,Lines.equal3,cont,Lines.scale _,first,?_⟩
    intro last
    exact (Lines.noD) (last)
  · change impliesAll .strong .injective
    intro m E inst p att h
    exact Atlas.exactInj p ((Atlas.recovery p).mpr (Atlas.stableGap p (h)))
  · change counter .minimizers .coherence
    have cont : Continuous Tables.high.A := continuous_id
    have first : Atlas.strong Tables.high := Tables.strong _
    refine ⟨_,Tables.high,cont,fun _ _ => rfl,Atlas.weak Tables.high ((Atlas.stability Tables.high).mp (first)),?_⟩
    intro last
    exact (Tables.badCoherence) (last)
  · change counter .minimizers .rip
    have cont : Continuous Tables.negative.A := continuous_id
    have first : Atlas.strong Tables.negative := Tables.strong _
    refine ⟨_,Tables.negative,cont,fun _ _ => rfl,Atlas.weak Tables.negative ((Atlas.stability Tables.negative).mp (first)),?_⟩
    intro last
    exact (Tables.orthFails) (Atlas.orth Tables.negative (last))
  · change counter .minimizers .upper
    have cont : Continuous Tables.positive.A := continuous_id
    have first : Atlas.strong Tables.positive := Tables.strong _
    refine ⟨_,Tables.positive,cont,fun _ _ => rfl,Atlas.weak Tables.positive ((Atlas.stability Tables.positive).mp (first)),?_⟩
    intro last
    exact (Tables.upperFails) (last)
  · change counter .minimizers .orthogonal
    have cont : Continuous Tables.negative.A := continuous_id
    have first : Atlas.strong Tables.negative := Tables.strong _
    refine ⟨_,Tables.negative,cont,fun _ _ => rfl,Atlas.weak Tables.negative ((Atlas.stability Tables.negative).mp (first)),?_⟩
    intro last
    exact (Tables.orthFails) (last)
  · change counter .minimizers .lower
    have cont : Continuous Lines.equal3.A := Lines.continuousMap _
    have first : Atlas.strong Lines.equal3 := Lines.strongGood
    refine ⟨_,Lines.equal3,cont,Lines.scale _,Atlas.weak Lines.equal3 ((Atlas.stability Lines.equal3).mp (first)),?_⟩
    intro last
    exact (Lines.badRank ![1,1,1] 1 2 (by norm_num) rfl) (last)
  · change counter .minimizers .strong
    have cont : Continuous Lines.moderate.A := Lines.continuousMap _
    have first : Atlas.minimizers Lines.moderate := Lines.moderateGood
    refine ⟨_,Lines.moderate,cont,Lines.scale _,first,?_⟩
    intro last
    exact (Lines.moderateFails) (last)
  · change impliesAll .minimizers .minimizers
    intro m E inst p att h
    exact h
  · change impliesAll .minimizers .exactL1
    intro m E inst p att h
    exact Fibres.minimizerExact p att (h)
  · change impliesAll .minimizers .free
    intro m E inst p att h
    exact Atlas.positiveTarget p (Fibres.minimizerExact p att (h))
  · change impliesAll .minimizers .constrained
    intro m E inst p att h
    exact Atlas.restrict p (Atlas.positiveTarget p (Fibres.minimizerExact p att (h)))
  · change counter .minimizers .determined
    have cont : Continuous Lines.equal3.A := Lines.continuousMap _
    have first : Atlas.strong Lines.equal3 := Lines.strongGood
    refine ⟨_,Lines.equal3,cont,Lines.scale _,Atlas.weak Lines.equal3 ((Atlas.stability Lines.equal3).mp (first)),?_⟩
    intro last
    exact (Lines.noD) (last)
  · change impliesAll .minimizers .injective
    intro m E inst p att h
    exact Atlas.exactInj p (Fibres.minimizerExact p att (h))
  · change counter .exactL1 .coherence
    have cont : Continuous Tables.high.A := continuous_id
    have first : Atlas.strong Tables.high := Tables.strong _
    refine ⟨_,Tables.high,cont,fun _ _ => rfl,(Atlas.recovery Tables.high).mpr (Atlas.stableGap Tables.high (first)),?_⟩
    intro last
    exact (Tables.badCoherence) (last)
  · change counter .exactL1 .rip
    have cont : Continuous Tables.negative.A := continuous_id
    have first : Atlas.strong Tables.negative := Tables.strong _
    refine ⟨_,Tables.negative,cont,fun _ _ => rfl,(Atlas.recovery Tables.negative).mpr (Atlas.stableGap Tables.negative (first)),?_⟩
    intro last
    exact (Tables.orthFails) (Atlas.orth Tables.negative (last))
  · change counter .exactL1 .upper
    have cont : Continuous Tables.positive.A := continuous_id
    have first : Atlas.strong Tables.positive := Tables.strong _
    refine ⟨_,Tables.positive,cont,fun _ _ => rfl,(Atlas.recovery Tables.positive).mpr (Atlas.stableGap Tables.positive (first)),?_⟩
    intro last
    exact (Tables.upperFails) (last)
  · change counter .exactL1 .orthogonal
    have cont : Continuous Tables.negative.A := continuous_id
    have first : Atlas.strong Tables.negative := Tables.strong _
    refine ⟨_,Tables.negative,cont,fun _ _ => rfl,(Atlas.recovery Tables.negative).mpr (Atlas.stableGap Tables.negative (first)),?_⟩
    intro last
    exact (Tables.orthFails) (last)
  · change counter .exactL1 .lower
    have cont : Continuous Lines.equal3.A := Lines.continuousMap _
    have first : Atlas.strong Lines.equal3 := Lines.strongGood
    refine ⟨_,Lines.equal3,cont,Lines.scale _,(Atlas.recovery Lines.equal3).mpr (Atlas.stableGap Lines.equal3 (first)),?_⟩
    intro last
    exact (Lines.badRank ![1,1,1] 1 2 (by norm_num) rfl) (last)
  · change counter .exactL1 .strong
    have cont : Continuous Lines.moderate.A := Lines.continuousMap _
    have first : Atlas.minimizers Lines.moderate := Lines.moderateGood
    refine ⟨_,Lines.moderate,cont,Lines.scale _,Fibres.minimizerExact Lines.moderate (existsOpt Lines.moderate cont) (first),?_⟩
    intro last
    exact (Lines.moderateFails) (last)
  · change counter .exactL1 .minimizers
    have cont : Continuous Lines.demanding.A := Lines.continuousMap _
    have first : Atlas.exactL1 Lines.demanding := Lines.exactGood
    refine ⟨_,Lines.demanding,cont,Lines.scale _,first,?_⟩
    intro last
    exact (Lines.demandFails) (last)
  · change impliesAll .exactL1 .exactL1
    intro m E inst p att h
    exact h
  · change impliesAll .exactL1 .free
    intro m E inst p att h
    exact Atlas.positiveTarget p (h)
  · change impliesAll .exactL1 .constrained
    intro m E inst p att h
    exact Atlas.restrict p (Atlas.positiveTarget p (h))
  · change counter .exactL1 .determined
    have cont : Continuous Lines.equal3.A := Lines.continuousMap _
    have first : Atlas.strong Lines.equal3 := Lines.strongGood
    refine ⟨_,Lines.equal3,cont,Lines.scale _,(Atlas.recovery Lines.equal3).mpr (Atlas.stableGap Lines.equal3 (first)),?_⟩
    intro last
    exact (Lines.noD) (last)
  · change impliesAll .exactL1 .injective
    intro m E inst p att h
    exact Atlas.exactInj p (h)
  · change counter .free .coherence
    have cont : Continuous Tables.high.A := continuous_id
    have first : Atlas.strong Tables.high := Tables.strong _
    refine ⟨_,Tables.high,cont,fun _ _ => rfl,Atlas.positiveTarget Tables.high ((Atlas.recovery Tables.high).mpr (Atlas.stableGap Tables.high (first))),?_⟩
    intro last
    exact (Tables.badCoherence) (last)
  · change counter .free .rip
    have cont : Continuous Tables.negative.A := continuous_id
    have first : Atlas.strong Tables.negative := Tables.strong _
    refine ⟨_,Tables.negative,cont,fun _ _ => rfl,Atlas.positiveTarget Tables.negative ((Atlas.recovery Tables.negative).mpr (Atlas.stableGap Tables.negative (first))),?_⟩
    intro last
    exact (Tables.orthFails) (Atlas.orth Tables.negative (last))
  · change counter .free .upper
    have cont : Continuous Tables.positive.A := continuous_id
    have first : Atlas.strong Tables.positive := Tables.strong _
    refine ⟨_,Tables.positive,cont,fun _ _ => rfl,Atlas.positiveTarget Tables.positive ((Atlas.recovery Tables.positive).mpr (Atlas.stableGap Tables.positive (first))),?_⟩
    intro last
    exact (Tables.upperFails) (last)
  · change counter .free .orthogonal
    have cont : Continuous Tables.negative.A := continuous_id
    have first : Atlas.strong Tables.negative := Tables.strong _
    refine ⟨_,Tables.negative,cont,fun _ _ => rfl,Atlas.positiveTarget Tables.negative ((Atlas.recovery Tables.negative).mpr (Atlas.stableGap Tables.negative (first))),?_⟩
    intro last
    exact (Tables.orthFails) (last)
  · change counter .free .lower
    have cont : Continuous Lines.equal3.A := Lines.continuousMap _
    have first : Atlas.strong Lines.equal3 := Lines.strongGood
    refine ⟨_,Lines.equal3,cont,Lines.scale _,Atlas.positiveTarget Lines.equal3 ((Atlas.recovery Lines.equal3).mpr (Atlas.stableGap Lines.equal3 (first))),?_⟩
    intro last
    exact (Lines.badRank ![1,1,1] 1 2 (by norm_num) rfl) (last)
  · change counter .free .strong
    have cont : Continuous Lines.massOnly.A := Lines.continuousMap _
    have first : Atlas.free Lines.massOnly := Lines.goodF
    refine ⟨_,Lines.massOnly,cont,Lines.scale _,first,?_⟩
    intro last
    exact (Lines.noID) (Atlas.exactInj Lines.massOnly ((Atlas.recovery Lines.massOnly).mpr (Atlas.stableGap Lines.massOnly (last))))
  · change counter .free .minimizers
    have cont : Continuous Lines.massOnly.A := Lines.continuousMap _
    have first : Atlas.free Lines.massOnly := Lines.goodF
    refine ⟨_,Lines.massOnly,cont,Lines.scale _,first,?_⟩
    intro last
    exact (Lines.noID) (Atlas.exactInj Lines.massOnly (Fibres.minimizerExact Lines.massOnly (existsOpt Lines.massOnly cont) (last)))
  · change counter .free .exactL1
    have cont : Continuous Lines.massOnly.A := Lines.continuousMap _
    have first : Atlas.free Lines.massOnly := Lines.goodF
    refine ⟨_,Lines.massOnly,cont,Lines.scale _,first,?_⟩
    intro last
    exact (Lines.noID) (Atlas.exactInj Lines.massOnly (last))
  · change impliesAll .free .free
    intro m E inst p att h
    exact h
  · change impliesAll .free .constrained
    intro m E inst p att h
    exact Atlas.restrict p (h)
  · change counter .free .determined
    have cont : Continuous Lines.massOnly.A := Lines.continuousMap _
    have first : Atlas.free Lines.massOnly := Lines.goodF
    refine ⟨_,Lines.massOnly,cont,Lines.scale _,first,?_⟩
    intro last
    exact (Lines.noID) (Atlas.signInj Lines.massOnly ((Atlas.count Lines.massOnly).mpr (last)))
  · change counter .free .injective
    have cont : Continuous Lines.massOnly.A := Lines.continuousMap _
    have first : Atlas.free Lines.massOnly := Lines.goodF
    refine ⟨_,Lines.massOnly,cont,Lines.scale _,first,?_⟩
    intro last
    exact (Lines.noID) (last)
  · change counter .constrained .coherence
    have cont : Continuous Tables.high.A := continuous_id
    have first : Atlas.strong Tables.high := Tables.strong _
    refine ⟨_,Tables.high,cont,fun _ _ => rfl,Atlas.restrict Tables.high (Atlas.positiveTarget Tables.high ((Atlas.recovery Tables.high).mpr (Atlas.stableGap Tables.high (first)))),?_⟩
    intro last
    exact (Tables.badCoherence) (last)
  · change counter .constrained .rip
    have cont : Continuous Tables.negative.A := continuous_id
    have first : Atlas.strong Tables.negative := Tables.strong _
    refine ⟨_,Tables.negative,cont,fun _ _ => rfl,Atlas.restrict Tables.negative (Atlas.positiveTarget Tables.negative ((Atlas.recovery Tables.negative).mpr (Atlas.stableGap Tables.negative (first)))),?_⟩
    intro last
    exact (Tables.orthFails) (Atlas.orth Tables.negative (last))
  · change counter .constrained .upper
    have cont : Continuous Tables.positive.A := continuous_id
    have first : Atlas.strong Tables.positive := Tables.strong _
    refine ⟨_,Tables.positive,cont,fun _ _ => rfl,Atlas.restrict Tables.positive (Atlas.positiveTarget Tables.positive ((Atlas.recovery Tables.positive).mpr (Atlas.stableGap Tables.positive (first)))),?_⟩
    intro last
    exact (Tables.upperFails) (last)
  · change counter .constrained .orthogonal
    have cont : Continuous Tables.negative.A := continuous_id
    have first : Atlas.strong Tables.negative := Tables.strong _
    refine ⟨_,Tables.negative,cont,fun _ _ => rfl,Atlas.restrict Tables.negative (Atlas.positiveTarget Tables.negative ((Atlas.recovery Tables.negative).mpr (Atlas.stableGap Tables.negative (first)))),?_⟩
    intro last
    exact (Tables.orthFails) (last)
  · change counter .constrained .lower
    have cont : Continuous Lines.positiveID.A := Lines.continuousMap _
    have first : Atlas.determined Lines.positiveID := Lines.goodD
    refine ⟨_,Lines.positiveID,cont,Lines.scale _,Atlas.detFree Lines.positiveID (first),?_⟩
    intro last
    exact (Lines.badRank ![1,1,-1,-4] 1 2 (by norm_num) rfl) (last)
  · change counter .constrained .strong
    have cont : Continuous Lines.positiveOnly.A := Lines.continuousMap _
    have first : Atlas.constrained Lines.positiveOnly := Lines.goodC
    refine ⟨_,Lines.positiveOnly,cont,Lines.scale _,first,?_⟩
    intro last
    exact (Lines.badF) (Atlas.positiveTarget Lines.positiveOnly ((Atlas.recovery Lines.positiveOnly).mpr (Atlas.stableGap Lines.positiveOnly (last))))
  · change counter .constrained .minimizers
    have cont : Continuous Lines.positiveOnly.A := Lines.continuousMap _
    have first : Atlas.constrained Lines.positiveOnly := Lines.goodC
    refine ⟨_,Lines.positiveOnly,cont,Lines.scale _,first,?_⟩
    intro last
    exact (Lines.badF) (Atlas.positiveTarget Lines.positiveOnly (Fibres.minimizerExact Lines.positiveOnly (existsOpt Lines.positiveOnly cont) (last)))
  · change counter .constrained .exactL1
    have cont : Continuous Lines.positiveOnly.A := Lines.continuousMap _
    have first : Atlas.constrained Lines.positiveOnly := Lines.goodC
    refine ⟨_,Lines.positiveOnly,cont,Lines.scale _,first,?_⟩
    intro last
    exact (Lines.badF) (Atlas.positiveTarget Lines.positiveOnly (last))
  · change counter .constrained .free
    have cont : Continuous Lines.positiveOnly.A := Lines.continuousMap _
    have first : Atlas.constrained Lines.positiveOnly := Lines.goodC
    refine ⟨_,Lines.positiveOnly,cont,Lines.scale _,first,?_⟩
    intro last
    exact (Lines.badF) (last)
  · change impliesAll .constrained .constrained
    intro m E inst p att h
    exact h
  · change counter .constrained .determined
    have cont : Continuous Lines.massOnly.A := Lines.continuousMap _
    have first : Atlas.free Lines.massOnly := Lines.goodF
    refine ⟨_,Lines.massOnly,cont,Lines.scale _,Atlas.restrict Lines.massOnly (first),?_⟩
    intro last
    exact (Lines.noID) (Atlas.signInj Lines.massOnly ((Atlas.count Lines.massOnly).mpr (last)))
  · change counter .constrained .injective
    have cont : Continuous Lines.massOnly.A := Lines.continuousMap _
    have first : Atlas.free Lines.massOnly := Lines.goodF
    refine ⟨_,Lines.massOnly,cont,Lines.scale _,Atlas.restrict Lines.massOnly (first),?_⟩
    intro last
    exact (Lines.noID) (last)
  · change counter .determined .coherence
    have cont : Continuous Tables.high.A := continuous_id
    have first : Atlas.determined Tables.high := Tables.pos _
    refine ⟨_,Tables.high,cont,fun _ _ => rfl,first,?_⟩
    intro last
    exact (Tables.badCoherence) (last)
  · change counter .determined .rip
    have cont : Continuous Tables.negative.A := continuous_id
    have first : Atlas.determined Tables.negative := Tables.pos _
    refine ⟨_,Tables.negative,cont,fun _ _ => rfl,first,?_⟩
    intro last
    exact (Tables.orthFails) (Atlas.orth Tables.negative (last))
  · change counter .determined .upper
    have cont : Continuous Tables.positive.A := continuous_id
    have first : Atlas.determined Tables.positive := Tables.pos _
    refine ⟨_,Tables.positive,cont,fun _ _ => rfl,first,?_⟩
    intro last
    exact (Tables.upperFails) (last)
  · change counter .determined .orthogonal
    have cont : Continuous Tables.negative.A := continuous_id
    have first : Atlas.determined Tables.negative := Tables.pos _
    refine ⟨_,Tables.negative,cont,fun _ _ => rfl,first,?_⟩
    intro last
    exact (Tables.orthFails) (last)
  · change counter .determined .lower
    have cont : Continuous Lines.positiveID.A := Lines.continuousMap _
    have first : Atlas.determined Lines.positiveID := Lines.goodD
    refine ⟨_,Lines.positiveID,cont,Lines.scale _,first,?_⟩
    intro last
    exact (Lines.badRank ![1,1,-1,-4] 1 2 (by norm_num) rfl) (last)
  · change counter .determined .strong
    have cont : Continuous Lines.positiveID.A := Lines.continuousMap _
    have first : Atlas.determined Lines.positiveID := Lines.goodD
    refine ⟨_,Lines.positiveID,cont,Lines.scale _,first,?_⟩
    intro last
    exact (Lines.badDF) (Atlas.positiveTarget Lines.positiveID ((Atlas.recovery Lines.positiveID).mpr (Atlas.stableGap Lines.positiveID (last))))
  · change counter .determined .minimizers
    have cont : Continuous Lines.positiveID.A := Lines.continuousMap _
    have first : Atlas.determined Lines.positiveID := Lines.goodD
    refine ⟨_,Lines.positiveID,cont,Lines.scale _,first,?_⟩
    intro last
    exact (Lines.badDF) (Atlas.positiveTarget Lines.positiveID (Fibres.minimizerExact Lines.positiveID (existsOpt Lines.positiveID cont) (last)))
  · change counter .determined .exactL1
    have cont : Continuous Lines.positiveID.A := Lines.continuousMap _
    have first : Atlas.determined Lines.positiveID := Lines.goodD
    refine ⟨_,Lines.positiveID,cont,Lines.scale _,first,?_⟩
    intro last
    exact (Lines.badDF) (Atlas.positiveTarget Lines.positiveID (last))
  · change counter .determined .free
    have cont : Continuous Lines.positiveID.A := Lines.continuousMap _
    have first : Atlas.determined Lines.positiveID := Lines.goodD
    refine ⟨_,Lines.positiveID,cont,Lines.scale _,first,?_⟩
    intro last
    exact (Lines.badDF) (last)
  · change impliesAll .determined .constrained
    intro m E inst p att h
    exact Atlas.detFree p (h)
  · change impliesAll .determined .determined
    intro m E inst p att h
    exact h
  · change impliesAll .determined .injective
    intro m E inst p att h
    exact Atlas.signInj p ((Atlas.count p).mpr (h))
  · change counter .injective .coherence
    have cont : Continuous Tables.high.A := continuous_id
    have first : Atlas.strong Tables.high := Tables.strong _
    refine ⟨_,Tables.high,cont,fun _ _ => rfl,Atlas.exactInj Tables.high ((Atlas.recovery Tables.high).mpr (Atlas.stableGap Tables.high (first))),?_⟩
    intro last
    exact (Tables.badCoherence) (last)
  · change counter .injective .rip
    have cont : Continuous Tables.negative.A := continuous_id
    have first : Atlas.strong Tables.negative := Tables.strong _
    refine ⟨_,Tables.negative,cont,fun _ _ => rfl,Atlas.exactInj Tables.negative ((Atlas.recovery Tables.negative).mpr (Atlas.stableGap Tables.negative (first))),?_⟩
    intro last
    exact (Tables.orthFails) (Atlas.orth Tables.negative (last))
  · change counter .injective .upper
    have cont : Continuous Tables.positive.A := continuous_id
    have first : Atlas.strong Tables.positive := Tables.strong _
    refine ⟨_,Tables.positive,cont,fun _ _ => rfl,Atlas.exactInj Tables.positive ((Atlas.recovery Tables.positive).mpr (Atlas.stableGap Tables.positive (first))),?_⟩
    intro last
    exact (Tables.upperFails) (last)
  · change counter .injective .orthogonal
    have cont : Continuous Tables.negative.A := continuous_id
    have first : Atlas.strong Tables.negative := Tables.strong _
    refine ⟨_,Tables.negative,cont,fun _ _ => rfl,Atlas.exactInj Tables.negative ((Atlas.recovery Tables.negative).mpr (Atlas.stableGap Tables.negative (first))),?_⟩
    intro last
    exact (Tables.orthFails) (last)
  · change counter .injective .lower
    have cont : Continuous Lines.identifiable.A := Lines.continuousMap _
    have first : Atlas.injective Lines.identifiable := Lines.uniqueGood
    refine ⟨_,Lines.identifiable,cont,Lines.scale _,first,?_⟩
    intro last
    exact (Lines.badRank ![1,1,-3] 1 2 (by norm_num) rfl) (last)
  · change counter .injective .strong
    have cont : Continuous Lines.identifiable.A := Lines.continuousMap _
    have first : Atlas.injective Lines.identifiable := Lines.uniqueGood
    refine ⟨_,Lines.identifiable,cont,Lines.scale _,first,?_⟩
    intro last
    exact (Lines.uniqueFails) (Atlas.restrict Lines.identifiable (Atlas.positiveTarget Lines.identifiable ((Atlas.recovery Lines.identifiable).mpr (Atlas.stableGap Lines.identifiable (last)))))
  · change counter .injective .minimizers
    have cont : Continuous Lines.identifiable.A := Lines.continuousMap _
    have first : Atlas.injective Lines.identifiable := Lines.uniqueGood
    refine ⟨_,Lines.identifiable,cont,Lines.scale _,first,?_⟩
    intro last
    exact (Lines.uniqueFails) (Atlas.restrict Lines.identifiable (Atlas.positiveTarget Lines.identifiable (Fibres.minimizerExact Lines.identifiable (existsOpt Lines.identifiable cont) (last))))
  · change counter .injective .exactL1
    have cont : Continuous Lines.identifiable.A := Lines.continuousMap _
    have first : Atlas.injective Lines.identifiable := Lines.uniqueGood
    refine ⟨_,Lines.identifiable,cont,Lines.scale _,first,?_⟩
    intro last
    exact (Lines.uniqueFails) (Atlas.restrict Lines.identifiable (Atlas.positiveTarget Lines.identifiable (last)))
  · change counter .injective .free
    have cont : Continuous Lines.identifiable.A := Lines.continuousMap _
    have first : Atlas.injective Lines.identifiable := Lines.uniqueGood
    refine ⟨_,Lines.identifiable,cont,Lines.scale _,first,?_⟩
    intro last
    exact (Lines.uniqueFails) (Atlas.restrict Lines.identifiable (last))
  · change counter .injective .constrained
    have cont : Continuous Lines.identifiable.A := Lines.continuousMap _
    have first : Atlas.injective Lines.identifiable := Lines.uniqueGood
    refine ⟨_,Lines.identifiable,cont,Lines.scale _,first,?_⟩
    intro last
    exact (Lines.uniqueFails) (last)
  · change counter .injective .determined
    have cont : Continuous Lines.identifiable.A := Lines.continuousMap _
    have first : Atlas.injective Lines.identifiable := Lines.uniqueGood
    refine ⟨_,Lines.identifiable,cont,Lines.scale _,first,?_⟩
    intro last
    exact (Lines.uniqueFails) (Atlas.detFree Lines.identifiable (last))
  · change impliesAll .injective .injective
    intro m E inst p att h
    exact h
def universally (u v : Atom) :=
  ∀ {m : ℕ} {E : Type} [AddCommGroup E] (q : Model m E), attained q → holds q u → holds q v

def linearly (u v : Atom) :=
  ∀ {m : ℕ} (q : Model m (V m)), Continuous q.A →
    (∀ (r : ℝ) x, q.A (r • x) = r • q.A x) → holds q u → holds q v

theorem sound (u v : Atom) (h : reaches (tag u) (tag v)) : universally u v := by
  have ok := decidePair (tag u) (tag v)
  rw [if_pos h] at ok
  intro m E inst q ha hu
  exact (reduceAtom q v).mpr (ok q ha ((reduceAtom q u).mp hu))

theorem special (u v : Atom) (h : universally u v) : linearly u v :=
  fun q cont _ => h q (existsOpt q cont)

theorem complete (u v : Atom) (h : linearly u v) : reaches (tag u) (tag v) := by
  by_contra no
  have ok := decidePair (tag u) (tag v)
  rw [if_neg no] at ok
  obtain ⟨m,q,hc,hl,yes,bad⟩ := ok
  exact bad ((reduceAtom q v).mp (h q hc hl ((reduceAtom q u).mpr yes)))

theorem classification (u v : Atom) : universally u v ↔ reaches (tag u) (tag v) :=
  ⟨fun h => complete u v (special u v h),sound u v⟩

theorem linearClassification (u v : Atom) : linearly u v ↔ reaches (tag u) (tag v) :=
  ⟨complete u v,fun h => special u v (sound u v h)⟩
end Complete
