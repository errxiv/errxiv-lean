import Mathlib.Analysis.SpecialFunctions.Exp

-- SpecMass.lean
-- Speculative sampling mass decomposition (Leviathan et al. 2023; Chen et al. 2023).
-- acceptMass / residual are the pointwise primitives; totals are finite sums over
-- an arbitrary vocabulary ι. No normalization is assumed beyond the stated hp.
namespace SpecMass

def acceptMass (p q : ℝ) : ℝ := min p q

def residual (p q : ℝ) : ℝ := max (p - q) 0

theorem accept_add_residual (p q : ℝ) : acceptMass p q + residual p q = p := by
  rcases le_total p q with h | h
  · rw [acceptMass, residual, min_eq_left h, max_eq_right (sub_nonpos.2 h), add_zero]
  · rw [acceptMass, residual, min_eq_right h, max_eq_left (sub_nonneg.2 h)]; ring

theorem residual_nonneg (p q : ℝ) : 0 ≤ residual p q := le_max_right _ _

def totalAccept {ι : Type*} (s : Finset ι) (p q : ι → ℝ) : ℝ :=
  ∑ x ∈ s, acceptMass (p x) (q x)

def totalResidual {ι : Type*} (s : Finset ι) (p q : ι → ℝ) : ℝ :=
  ∑ x ∈ s, residual (p x) (q x)

variable {ι : Type*} (s : Finset ι) (p q : ι → ℝ)
variable (hp : ∑ x ∈ s, p x = 1)
variable {x : ι} (hx : x ∈ s)

include hp in
theorem totalAccept_add_totalResidual :
    totalAccept s p q + totalResidual s p q = 1 := by
  rw [totalAccept, totalResidual, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (fun y _ => accept_add_residual (p y) (q y)), hp]

omit hp in
include hx in
theorem residual_eq_zero_of_totalResidual_eq_zero (h : totalResidual s p q = 0) :
    residual (p x) (q x) = 0 := by
  rw [totalResidual, Finset.sum_eq_zero_iff_of_nonneg
    (fun y _ => residual_nonneg (p y) (q y))] at h
  exact h x hx

end SpecMass

-- Chen.lean
-- Speculative sampling: Leviathan et al. 2023; Chen et al. 2023.
namespace Chen

variable {ι : Type*} (s : Finset ι) (target draft : ι → ℝ)
variable (ht : ∑ x ∈ s, target x = 1) (hd : ∑ x ∈ s, draft x = 1)
variable {x : ι} (hx : x ∈ s)

noncomputable def rejectionProb : ℝ :=
  1 - SpecMass.totalAccept s target draft

include ht hd in
theorem rejectionProb_eq_totalResidual :
    rejectionProb s target draft = SpecMass.totalResidual s target draft := by
  have h := SpecMass.totalAccept_add_totalResidual s target draft ht
  unfold rejectionProb SpecMass.totalAccept at *
  linarith

noncomputable def residualWeight (x : ι) : ℝ :=
  SpecMass.residual (target x) (draft x)

noncomputable def resampleWeight (x : ι) : ℝ :=
  if SpecMass.totalResidual s target draft = 0 then 0
  else residualWeight target draft x / SpecMass.totalResidual s target draft

include ht hd hx in
theorem resampleWeight_mul_rejectionProb :
    resampleWeight s target draft x * rejectionProb s target draft =
      SpecMass.residual (target x) (draft x) := by
  rw [rejectionProb_eq_totalResidual s target draft ht hd]
  unfold resampleWeight residualWeight
  by_cases hz : SpecMass.totalResidual s target draft = 0
  · rw [if_pos hz, zero_mul]
    exact (SpecMass.residual_eq_zero_of_totalResidual_eq_zero
      s target draft hx hz).symm
  · rw [if_neg hz]
    field_simp

include ht hd hx in
theorem single_token_recovery :
    SpecMass.acceptMass (target x) (draft x) +
      rejectionProb s target draft * resampleWeight s target draft x =
      target x := by
  rw [mul_comm, resampleWeight_mul_rejectionProb s target draft ht hd hx]
  exact SpecMass.accept_add_residual (target x) (draft x)

end Chen

-- Leviathan.lean
-- Leviathan et al., Appendix A.1, PDF page 11: paper p = target, q = draft.
-- Only the actual acceptance rule and target recovery; sums live in Chen.

namespace Leviathan

noncomputable def acceptFactor (p q : ℝ) : ℝ := min 1 (p / q)

-- Accepted mass of the paper's rule, zero draft handled separately.
noncomputable def acceptedJoint (p q : ℝ) : ℝ :=
  if q = 0 then 0 else q * acceptFactor p q

theorem acceptedJoint_eq_acceptMass_of_pos {p q : ℝ} (hq : 0 < q) :
    acceptedJoint p q = SpecMass.acceptMass p q := by
  have hne : q ≠ 0 := ne_of_gt hq
  unfold acceptedJoint acceptFactor SpecMass.acceptMass
  rw [if_neg hne]
  rcases le_total p q with h | h
  · have hr : p / q ≤ 1 := by
      rw [div_le_one hq]
      exact h
    rw [min_eq_right hr, min_eq_left h]
    field_simp
  · have hr : 1 ≤ p / q := by
      rw [le_div_iff₀ hq]
      ring_nf
      exact h
    rw [min_eq_left hr, min_eq_right h]
    field_simp

theorem acceptedJoint_zero (p : ℝ) : acceptedJoint p 0 = 0 := by
  simp [acceptedJoint]

-- Both masses nonnegative: hp gives min p 0 = 0, hq gives the positive branch.
theorem acceptedJoint_eq_acceptMass {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    acceptedJoint p q = SpecMass.acceptMass p q := by
  rcases hq.eq_or_lt with h | h
  · subst h
    rw [acceptedJoint_zero, SpecMass.acceptMass, min_eq_right hp]
  · exact acceptedJoint_eq_acceptMass_of_pos h

theorem target_recovery {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    acceptedJoint p q + SpecMass.residual p q = p := by
  rw [acceptedJoint_eq_acceptMass hp hq]
  exact SpecMass.accept_add_residual p q

end Leviathan
