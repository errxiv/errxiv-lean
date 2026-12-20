import AttentionWeights

-- Scaled dot-product attention (Vaswani et al. 2017): 1/√d keeps unit variance.
noncomputable section
namespace Attention

theorem variance_factor {d : ℝ} (hd : 0 < d) : (1 / Real.sqrt d)^2 * d = 1 := by
  rw [div_pow, one_pow, Real.sq_sqrt hd.le, one_div_mul_cancel hd.ne']

theorem sum_second_moment {Ω : Type*} {d : ℕ} (E : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (X : Fin d → Ω → ℝ)
    (moments : ∀ i j, E (X i * X j) = if i = j then 1 else 0) :
    E ((∑ i, X i) * (∑ j, X j)) = (d : ℝ) := by
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, moments]
  simp

theorem normalized_second_moment {Ω : Type*} {d : ℕ} (hd : 0 < d)
    (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (X : Fin d → Ω → ℝ)
    (moments : ∀ i j, E (X i * X j) = if i = j then 1 else 0) :
    (1 / Real.sqrt d)^2 * E ((∑ i, X i) * (∑ j, X j)) = 1 := by
  rw [sum_second_moment E X moments]
  exact variance_factor (Nat.cast_pos.2 hd)

theorem sum_centered {Ω : Type*} {d : ℕ} (E : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (X : Fin d → Ω → ℝ) (centered : ∀ i, E (X i) = 0) : E (∑ i, X i) = 0 := by
  simp [map_sum, centered]

theorem scaled_moment_one {Ω : Type*} {d : ℕ} (hd : 0 < d)
    (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (X : Fin d → Ω → ℝ)
    (moments : ∀ i j, E (X i * X j) = if i = j then 1 else 0) :
    let Y := (1 / Real.sqrt d) • (∑ i, X i)
    E (Y * Y) = 1 := by
  dsimp only
  have eq : ((1 / Real.sqrt d) • (∑ i, X i)) * ((1 / Real.sqrt d) • (∑ i, X i)) =
      ((1 / Real.sqrt d)^2) • ((∑ i, X i) * (∑ i, X i)) := by
    funext w
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [eq, map_smul, smul_eq_mul]
  exact normalized_second_moment hd E X moments

end Attention
