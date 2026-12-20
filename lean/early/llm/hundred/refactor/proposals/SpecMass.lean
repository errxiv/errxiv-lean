import Mathlib.Data.Real.Basic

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

section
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

end
end SpecMass
