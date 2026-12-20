import Alternative

/- Finite catalogue of candidate seeds. We quantify over all measurements satisfying
the original model axioms. Lower bounds use four-dimensional separating examples. -/
namespace Cost
open Sources Atlas
inductive Atom where
  | coherence
  | pairBound
  | pairSides
  | rip
  | twoSides
  | upper
  | spectral
  | orthogonal
  | lower
  | pairLower
  | strong
  | competitors
  | fraction
  | margin
  | minimizers
  | exactL1
  | strict
  | half
  | tvExact
  | tvGap
  | truncated
  | direction
  | noDescent
  | fixedFibre
  | minimumUnique
  | free
  | signedGap
  | constrained
  | determined
  | escape
  | signs
  | outsideOnly
  | injective
  | spark
  | decoder
  | atMostOne
  | shortest
  | collision
  | block
  | blockSpark
  | blockDecoder
  | columns
  | onSupport
  deriving DecidableEq
inductive Role where
  | gram | rank | tail | positive
  deriving DecidableEq
inductive Input where
  | claim (a : Atom)
  | compatible | room | small | preserves
  deriving DecidableEq
variable {n : ℕ} {F : Type} [AddCommGroup F]

def holds (p : Model n F) : Atom → Prop
  | .coherence => Atlas.coherence p
  | .pairBound => Atlas.pairBound p
  | .pairSides => Atlas.pairSides p
  | .rip => Atlas.rip p
  | .twoSides => Atlas.twoSides p
  | .upper => Atlas.upper p
  | .spectral => Atlas.spectral p
  | .orthogonal => Atlas.orthogonal p
  | .lower => Atlas.lower p
  | .pairLower => Atlas.pairLower p
  | .strong => Atlas.strong p
  | .competitors => Atlas.competitors p
  | .fraction => Atlas.fraction p
  | .margin => Atlas.margin p
  | .minimizers => Atlas.minimizers p
  | .exactL1 => Atlas.exactL1 p
  | .strict => Atlas.strict p
  | .half => Atlas.half p
  | .tvExact => Atlas.tvExact p
  | .tvGap => Atlas.tvGap p
  | .truncated => Atlas.truncated p
  | .direction => Atlas.direction p
  | .noDescent => Atlas.noDescent p
  | .fixedFibre => Atlas.fixedFibre p
  | .minimumUnique => Atlas.minimumUnique p
  | .free => Atlas.free p
  | .signedGap => Atlas.signedGap p
  | .constrained => Atlas.constrained p
  | .determined => Atlas.determined p
  | .escape => Atlas.escape p
  | .signs => Atlas.signs p
  | .outsideOnly => Atlas.outsideOnly p
  | .injective => Atlas.injective p
  | .spark => Atlas.spark p
  | .decoder => Atlas.decoder p
  | .atMostOne => Atlas.atMostOne p
  | .shortest => Atlas.shortest p
  | .collision => Atlas.collision p
  | .block => Atlas.block p
  | .blockSpark => Atlas.blockSpark p
  | .blockDecoder => Atlas.blockDecoder p
  | .columns => Atlas.columns p
  | .onSupport => Atlas.onSupport p

def anchor (p : Model n F) : Role → Prop
  | .gram => coherence p
  | .rank => lower p
  | .tail => strong p
  | .positive => determined p
def fromRole : Atom → Role
  | .coherence => .gram
  | .pairBound => .gram
  | .pairSides => .gram
  | .rip => .gram
  | .twoSides => .gram
  | .upper => .gram
  | .spectral => .gram
  | .orthogonal => .gram
  | .lower => .rank
  | .pairLower => .rank
  | .strong => .tail
  | .competitors => .tail
  | .fraction => .tail
  | .margin => .tail
  | .minimizers => .tail
  | .exactL1 => .tail
  | .strict => .tail
  | .half => .tail
  | .tvExact => .tail
  | .tvGap => .tail
  | .truncated => .tail
  | .direction => .tail
  | .noDescent => .tail
  | .fixedFibre => .tail
  | .minimumUnique => .tail
  | .free => .tail
  | .signedGap => .tail
  | .constrained => .positive
  | .determined => .positive
  | .escape => .positive
  | .signs => .positive
  | .outsideOnly => .positive
  | .injective => .positive
  | .spark => .positive
  | .decoder => .positive
  | .atMostOne => .positive
  | .shortest => .positive
  | .collision => .positive
  | .block => .positive
  | .blockSpark => .positive
  | .blockDecoder => .positive
  | .columns => .positive
  | .onSupport => .positive

theorem derive (p : Model n F) (a : Atom) (h : anchor p (fromRole a)) : holds p a := by
  cases a with
  | coherence => exact h
  | pairBound => exact (Atlas.pair p).mp (h)
  | pairSides => exact (Atlas.pairSide p).mp ((Atlas.pair p).mp (h))
  | rip => exact Atlas.many p (h)
  | twoSides => exact (Atlas.both p).mp (Atlas.many p (h))
  | upper => exact Atlas.up p ((Atlas.both p).mp (Atlas.many p (h)))
  | spectral => exact (Atlas.spec p).mp (Atlas.up p ((Atlas.both p).mp (Atlas.many p (h))))
  | orthogonal => exact Atlas.orth p (Atlas.many p (h))
  | lower => exact h
  | pairLower => exact (Atlas.lowerEquiv p).mp (h)
  | strong => exact h
  | competitors => exact (Atlas.stability p).mp (h)
  | fraction => exact (Atlas.ratio p).mp (h)
  | margin => exact (Atlas.robustMargin p).mp ((Atlas.ratio p).mp (h))
  | minimizers => exact Atlas.weak p ((Atlas.stability p).mp (h))
  | exactL1 => exact (Atlas.recovery p).mpr (Atlas.stableGap p (h))
  | strict => exact Atlas.stableGap p (h)
  | half => exact (Atlas.mass p).mp (Atlas.stableGap p (h))
  | tvExact => exact (Atlas.tv p).mp ((Atlas.recovery p).mpr (Atlas.stableGap p (h)))
  | tvGap => exact (Atlas.gap p).mp (Atlas.stableGap p (h))
  | truncated => exact (Atlas.trunc p).mpr (Atlas.stableGap p (h))
  | direction => exact (Atlas.perturb p).mp ((Atlas.recovery p).mpr (Atlas.stableGap p (h)))
  | noDescent => exact (Atlas.descent p).mp ((Atlas.perturb p).mp ((Atlas.recovery p).mpr (Atlas.stableGap p (h))))
  | fixedFibre => exact (Atlas.fibres p).mpr ((Atlas.uniquelyBest p).mp ((Atlas.descent p).mp ((Atlas.perturb p).mp ((Atlas.recovery p).mpr (Atlas.stableGap p (h))))))
  | minimumUnique => exact (Atlas.uniquelyBest p).mp ((Atlas.descent p).mp ((Atlas.perturb p).mp ((Atlas.recovery p).mpr (Atlas.stableGap p (h)))))
  | free => exact Atlas.positiveTarget p ((Atlas.recovery p).mpr (Atlas.stableGap p (h)))
  | signedGap => exact (Atlas.signed p).mp (Atlas.positiveTarget p ((Atlas.recovery p).mpr (Atlas.stableGap p (h))))
  | constrained => exact Atlas.detFree p (h)
  | determined => exact h
  | escape => exact (Atlas.outside p).mp (h)
  | signs => exact (Atlas.count p).mpr (h)
  | outsideOnly => exact (Atlas.escaping p).mp ((Atlas.outside p).mp (h))
  | injective => exact Atlas.signInj p ((Atlas.count p).mpr (h))
  | spark => exact (Atlas.kernel p).mp (Atlas.signInj p ((Atlas.count p).mpr (h)))
  | decoder => exact (Atlas.decode p).mpr (Atlas.signInj p ((Atlas.count p).mpr (h)))
  | atMostOne => exact (Atlas.fibre p).mp (Atlas.signInj p ((Atlas.count p).mpr (h)))
  | shortest => exact (Atlas.sparseMin p).mp (Atlas.signInj p ((Atlas.count p).mpr (h)))
  | collision => exact (Atlas.collide p).mp ((Atlas.kernel p).mp (Atlas.signInj p ((Atlas.count p).mpr (h))))
  | block => exact (Atlas.scalarBlock p).mp (Atlas.signInj p ((Atlas.count p).mpr (h)))
  | blockSpark => exact (Atlas.bKernel p).mp ((Atlas.scalarBlock p).mp (Atlas.signInj p ((Atlas.count p).mpr (h))))
  | blockDecoder => exact (Atlas.bDecode p).mpr ((Atlas.scalarBlock p).mp (Atlas.signInj p ((Atlas.count p).mpr (h))))
  | columns => exact (Atlas.independent p).mp ((Atlas.kernel p).mp (Atlas.signInj p ((Atlas.count p).mpr (h))))
  | onSupport => exact (Atlas.restriction p).mp ((Atlas.independent p).mp ((Atlas.kernel p).mp (Atlas.signInj p ((Atlas.count p).mpr (h)))))

def assigned : Input → Role
  | .claim a => fromRole a
  | .compatible => .rank
  | .small => .tail
  | .preserves => .positive
  | .room => .gram

def accepts (p : Model n F) : Input → Prop
  | .claim a => holds p a
  | .compatible => compatible p
  | .small => small p
  | .preserves => Positive.preserves p.A
  | .room => room p

def generates (s : Finset Input) :=
  ∀ {n : ℕ} {F : Type} [AddCommGroup F] (p : Model n F),
    (∀ i ∈ s, accepts p i) → ∀ a, holds p a

noncomputable def witness : Role → Model 4 V
  | .gram => noMu
  | .rank => noLower
  | .tail => noStrong
  | .positive => baseFrame false

theorem apart (r : Role) : ¬anchor (witness r) r := by
  cases r with
  | gram => exact indispensableMu.2.2.2.2.2.2.2
  | rank => exact indispensableLower.2.2.2.2.2
  | tail => exact indispensableStrong.2.2.2.2.2.2
  | positive => exact indispensableDet.2.2.2.2.2.2

theorem other (r t : Role) (h : t ≠ r) : anchor (witness r) t := by
  obtain ⟨_,_,_,_,al,ast,ad,_⟩ := indispensableMu
  obtain ⟨bm,bs,bd,_,_,_⟩ := indispensableLower
  obtain ⟨_,_,_,cm,cl,cd,_⟩ := indispensableStrong
  obtain ⟨_,_,_,dm,dl,ds,_⟩ := indispensableDet
  cases r <;> cases t <;> first | exact (h rfl).elim | assumption

theorem passes (r : Role) (i : Input) (h : assigned i ≠ r) : accepts (witness r) i := by
  obtain ⟨ak,asmall,ar,ap,_,_,_,_⟩ := indispensableMu
  obtain ⟨_,_,_,bp,bsmall,_⟩ := indispensableLower
  have br := smallRoom _ bsmall
  obtain ⟨ck,cr,cp,_,_,_,_⟩ := indispensableStrong
  obtain ⟨dk,dsmall,dr,_,_,_,_⟩ := indispensableDet
  cases i with
  | claim a => exact derive _ a (other r _ h)
  | compatible => cases r <;> first | exact (h rfl).elim | assumption
  | room => cases r <;> assumption
  | small => cases r <;> first | exact (h rfl).elim | assumption
  | preserves => cases r <;> first | exact (h rfl).elim | assumption

def representative : Role → Atom
  | .gram => .coherence
  | .rank => .lower
  | .tail => .strong
  | .positive => .determined

theorem hits (s : Finset Input) (g : generates s) (r : Role) : r ∈ s.image assigned := by
  by_contra bad
  have allok : ∀ i ∈ s, accepts (witness r) i :=
    fun i hi => passes r i fun e => bad (Finset.mem_image.mpr ⟨i,hi,e⟩)
  have e := g (witness r) allok (representative r)
  apply apart r
  cases r <;> exact e

theorem lowerBound (s : Finset Input) (g : generates s) : 4 ≤ s.card := by
  let all : Finset Role := {.gram,.rank,.tail,.positive}
  have u : all ⊆ s.image assigned := fun r _ => hits s g r
  exact le_trans (show 4 ≤ all.card by decide) ((Finset.card_le_card u).trans Finset.card_image_le)

def plain : Finset Input :=
  [.claim .coherence, .claim .lower, .claim .strong, .claim .determined].toFinset
def paid : Finset Input := [.claim .coherence,.compatible,.small,.preserves].toFinset

theorem plainOK : generates plain := by
  intro n F inst p h a
  apply derive p a
  cases fromRole a with
  | gram => exact h (.claim .coherence) (by decide)
  | rank => exact h (.claim .lower) (by decide)
  | tail => exact h (.claim .strong) (by decide)
  | positive => exact h (.claim .determined) (by decide)

theorem paidOK : generates paid := by
  intro n F inst p h a
  have m : coherence p := h (.claim .coherence) (by decide)
  have k : compatible p := h .compatible (by decide)
  have s : small p := h .small (by decide)
  have pr : Positive.preserves p.A := h .preserves (by decide)
  have b := gramStable p k s m
  apply derive p a
  cases fromRole a with
  | gram => exact m
  | rank => exact gramLower p k m
  | tail => exact b
  | positive => exact consequence p b pr

theorem optimum : (∀ s, generates s → 4 ≤ s.card) ∧
    (generates plain ∧ plain.card = 4) ∧ (generates paid ∧ paid.card = 4) :=
  ⟨lowerBound,⟨plainOK,by decide⟩,paidOK,by decide⟩
end Cost
