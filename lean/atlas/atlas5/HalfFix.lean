import HalfPaper
open Real HalfZero
namespace HalfFix
noncomputable section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (A : E →L[ℝ] F) (f : E → ℝ) (μ : ℝ) (z : E)
def model (x : E) := μ * f x + (‖x-z‖^2 - μ * ‖A (x-z)‖^2)
theorem bound (p : 0 ≤ μ) (best : ∀ x, f z ≤ f x) (x : E) :
    (1 - μ * ‖A‖^2) * ‖x-z‖^2 ≤ model A f μ z x - model A f μ z z := by
  simp [model,-map_sub]
  have w := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm (x-z)) 2) p
  linarith [mul_le_mul_of_nonneg_left (best x) p]

theorem stable (p : 0 ≤ μ) (best : ∀ x, f z ≤ f x) (step : μ * ‖A‖^2 ≤ 1) :
    ∀ x, model A f μ z z ≤ model A f μ z x := by
  intro x
  linarith [bound A f μ z p best x,mul_nonneg (sub_nonneg.mpr step) (sq_nonneg ‖x-z‖)]

theorem unique (p : 0 ≤ μ) (best : ∀ x, f z ≤ f x) (step : μ * ‖A‖^2 < 1) :
    ∀ x, x ≠ z → model A f μ z z < model A f μ z x := by
  intro x ne
  have q := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  linarith [bound A f μ z p best x,mul_pos (sub_pos.mpr step) (pow_pos q 2)]

theorem necessaryTie (p : 0 ≤ μ) (best : ∀ x, f z ≤ f x) (step : μ * ‖A‖^2 ≤ 1)
    (x : E) (ne : x ≠ z) (eq : model A f μ z x = model A f μ z z) :
    μ * ‖A‖^2 = 1 ∧ f x = f z ∧ ‖A (x-z)‖ = ‖A‖ * ‖x-z‖ := by
  have e := step.eq_or_lt.resolve_right fun lt => (ne_of_lt (unique A f μ z p best lt x ne)) eq.symm
  have pos : 0 < μ := p.eq_or_lt.resolve_left fun u => by rw [← u] at e;norm_num at e
  have q := A.le_opNorm (x-z)
  have w := pow_le_pow_left₀ (norm_nonneg _) q 2
  simp [model,-map_sub] at eq
  have g : μ * (‖A‖ * ‖x-z‖)^2 = ‖x-z‖^2 := by rw [mul_pow,← mul_assoc,e,one_mul]
  have u := mul_le_mul_of_nonneg_left w p
  have r := mul_le_mul_of_nonneg_left (best x) p
  refine ⟨e,?_,?_⟩
  · apply mul_left_cancel₀ pos.ne'
    linarith
  · apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    apply mul_left_cancel₀ pos.ne'
    linarith

open HalfPaper
theorem expand (y lam s z x : ℝ) (a : ℝ) (ha : s * lam = 2*a^3) :
    model (ContinuousLinearMap.id ℝ ℝ) (objective lam y) s z x -
    model (ContinuousLinearMap.id ℝ ℝ) (objective lam y) s z z =
    cost a (B s y z) x - cost a (B s y z) z := by
  simp [model,objective,HalfZero.cost,B,sq_abs]
  linarith [congrArg (fun t => t*√|x|) ha,congrArg (fun t => t*√|z|) ha]
end
end HalfFix
