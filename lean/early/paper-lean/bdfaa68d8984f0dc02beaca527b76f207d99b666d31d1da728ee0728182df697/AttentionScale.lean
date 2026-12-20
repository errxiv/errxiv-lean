import AttentionWeights

noncomputable section
namespace Attention

variable {I : Type*}

/-- If the unscaled dot product has variance d, scaling by 1/√d has this variance
    factor. The probability assumptions yielding variance d are separate. -/
theorem variance_factor {d : ℝ} (hd : 0 < d) : (1 / Real.sqrt d)^2 * d = 1 := by
  have hs := Real.sq_sqrt hd.le
  have hn := (Real.sqrt_pos.2 hd).ne'
  field_simp [hs]
/-- Moment calculation behind footnote 4. X_i stands for q_i*k_i.
    For centered X_i, the second moment below is the variance.
    The hypothesis states exactly the diagonal and off-diagonal product moments used. -/
theorem sum_second_moment {Ω : Type*} {d : ℕ} (E : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (X : Fin d → Ω → ℝ)
    (moments : ∀ i j, E (X i * X j) = if i = j then 1 else 0) :
    E ((∑ i, X i) * (∑ j, X j)) = (d : ℝ) := by
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, moments]
  simp

/-- Entire conditional scaling calculation from moments to normalized second moment. -/
theorem normalized_second_moment {Ω : Type*} {d : ℕ} (hd : 0 < d)
    (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (X : Fin d → Ω → ℝ)
    (moments : ∀ i j, E (X i * X j) = if i = j then 1 else 0) :
    (1 / Real.sqrt d)^2 * E ((∑ i, X i) * (∑ j, X j)) = 1 := by
  rw [sum_second_moment E X moments]
  apply variance_factor
  exact_mod_cast hd
theorem sum_centered {Ω : Type*} {d : ℕ} (E : (Ω → ℝ) →ₗ[ℝ] ℝ)
    (X : Fin d → Ω → ℝ) (centered : ∀ i, E (X i) = 0) : E (∑ i, X i) = 0 := by
  simp [map_sum, centered]

/-- For a centered sum the normalized second moment is its variance. -/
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
