import PaperA9
namespace PaperLab.PageTen
noncomputable section

/-- W1922757677, PDF p.10, display below Lemma A.9. The one-dimensional
    identity has inverse norm one and every positive power of G − I is zero. -/
def displayed (g : ℝ) := |g⁻¹| = |∑' k : ℕ, (g-1)^(k+1)|

theorem identityFails : |(1:ℝ)-1| ≤ 1/2 ∧ ¬ displayed 1 := by
  simp [displayed]

/-- Merely inserting the k=0 term does not suffice for this sign of the ratio. -/
theorem signFails :
    |((3/2:ℝ)⁻¹)| ≠ |∑' k : ℕ, ((3/2:ℝ)-1)^k| := by
  rw [tsum_geometric_of_norm_lt_one (by norm_num : ‖(3/2:ℝ)-1‖ < 1)]
  norm_num [abs_div]

theorem proper (g : ℝ) (h : |g-1| < 1) :
    g⁻¹ = ∑' k : ℕ, (1-g)^k := by
  have v : ‖1-g‖ < 1 := by simpa [Real.norm_eq_abs,abs_sub_comm] using h
  rw [tsum_geometric_of_norm_lt_one v,sub_sub_cancel]

/-- Direct repair of the norm estimate. Works for finite-dimensional real
    and complex coefficient spaces without a series expansion. -/
theorem lower {E : Type} [NormedAddCommGroup E] (x y : E)
    (t : ‖y-x‖ ≤ ‖x‖/2) : ‖x‖ ≤ 2*‖y‖ := by
  rw [norm_sub_rev] at t
  linarith [norm_sub_norm_le x y]

theorem repair {K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E]
    [NormedSpace K E] [FiniteDimensional K E] (G : E →ₗ[K] E)
    (step : ∀ x, ‖G x-x‖ ≤ ‖x‖/2) :
    ∀ y, ∃ x, G x = y ∧ (∀ z, G z = y → z = x) ∧ ‖x‖ ≤ 2*‖y‖ := by
  have bound (x) := lower x _ (step x)
  have inj : Function.Injective G := by
    intro x z e
    have h := bound (x-z)
    rw [map_sub,e,sub_self,norm_zero,mul_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  intro y
  obtain ⟨x,rfl⟩ := LinearMap.injective_iff_surjective.mp inj y
  exact ⟨x,rfl,fun _ f => inj f,bound x⟩

end
end PaperLab.PageTen
