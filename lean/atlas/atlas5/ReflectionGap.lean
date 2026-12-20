import Hilbert
open RealSpace
namespace ReflectionGap
noncomputable section
def half (x : ℝ) := x / 2
theorem firm : Firm half := by
  rw [reflect]
  intro x y
  simp only [smul_eq_mul,half]
  rw [show 2 * (x / 2) - x = 0 by ring,show 2 * (y / 2) - y = 0 by ring,sub_self,norm_zero]
  exact norm_nonneg _
theorem shrinks : ¬ ∀ x y : ℝ, ‖x-y‖ ≤ ‖(2 * half x-x)-(2 * half y-y)‖ := by
  intro h
  have := h 1 0
  norm_num [half] at this
theorem reverse : ¬ Firm (fun x : ℝ => 2*x) ∧
    (∀ x y : ℝ, ‖x-y‖ ≤ ‖(2*(2*x)-x)-(2*(2*y)-y)‖) := by
  have e (x y : ℝ) : ‖(2*(2*x)-x)-(2*(2*y)-y)‖ = 3*‖x-y‖ := by
    rw [show (2*(2*x)-x)-(2*(2*y)-y) = 3*(x-y) by ring,norm_mul]
    norm_num
  constructor
  · intro h
    have u := (reflect _).mp h 1 0
    norm_num at u
  · intro x y
    rw [e]
    linarith [norm_nonneg (x-y)]
end
end ReflectionGap
