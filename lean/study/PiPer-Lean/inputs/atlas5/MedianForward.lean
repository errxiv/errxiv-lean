import MedianBreak
open Finset RangeCert
namespace MedianBound
noncomputable section
variable {I F : Type} [Fintype I] [DecidableEq I] [AddCommGroup F]
theorem split (x : I → ℝ) (K : Finset I) : cost x K + cost x Kᶜ = cost x univ :=
  sum_add_sum_compl _ _
theorem common (A : (I → ℝ) →+ F) (K : Finset I) (x y : I → ℝ) (C : ℝ)
    (hc : 1 < C) (e : A y = A x) (opt : cost y univ ≤ cost x univ)
    (h : ∀ w, A w = 0 → C * cost w K ≤ cost w Kᶜ) :
    cost (x-y) univ ≤ rate C * cost x Kᶜ := by
  have u := h (x-y) (by simp [e])
  have a : cost x K ≤ cost y K + cost (x-y) K := by
    unfold cost;rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [Pi.sub_apply,add_comm]
    simpa using abs_add_le (x i-y i) (y i)
  have b : cost (x-y) Kᶜ ≤ cost x Kᶜ + cost y Kᶜ := by
    unfold cost;rw [← sum_add_distrib]
    exact sum_le_sum (fun i _ => abs_sub _ _)
  rw [← split x K,← split y K] at opt
  have g : cost (x-y) Kᶜ - cost (x-y) K ≤ 2 * cost x Kᶜ := by linarith
  rw [← split (x-y) K,rate,div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hc)]
  linarith [mul_le_mul_of_nonneg_left g (by linarith : 0 ≤ C+1)]
end
end MedianBound
