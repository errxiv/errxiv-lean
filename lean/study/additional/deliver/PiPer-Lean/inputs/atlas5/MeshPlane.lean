import MeshMoment
open MeasureTheory Module Finset Real
open scoped RealInnerProductSpace
namespace Mesh
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def scores (U : Submodule ℝ E) (z : E) : Set ℝ :=
  {r | ∃ u : U, ‖u‖ = 1 ∧ ⟪(u : E), z⟫ = r}
theorem peak (U : Submodule ℝ E) (z : E) (d : 0 < finrank ℝ U) :
    IsGreatest (scores U z) ‖U.orthogonalProjection z‖ := by
  let v := U.orthogonalProjection z
  constructor
  · by_cases h : v = 0
    · let b := stdOrthonormalBasis ℝ U
      refine ⟨b ⟨0,d⟩,b.orthonormal.1 _,?_⟩
      rw [← U.inner_orthogonalProjection_eq_of_mem_left]
      change ⟪_, v⟫ = ‖v‖
      simp [h]
    · refine ⟨‖v‖⁻¹ • v,norm_smul_inv_norm h,?_⟩
      rw [← U.inner_orthogonalProjection_eq_of_mem_left,real_inner_smul_left]
      change _ * ⟪v,v⟫ = ‖v‖
      rw [real_inner_self_eq_norm_sq,pow_two,inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr h)]
  · rintro _ ⟨u,p,rfl⟩
    rw [← U.inner_orthogonalProjection_eq_of_mem_left]
    exact (le_abs_self _).trans ((abs_real_inner_le_norm u _).trans (by rw [p,one_mul]))

theorem hits (U Y : Submodule ℝ E) (dim : finrank ℝ E < finrank ℝ U + finrank ℝ Y) :
    ∃ v : E, v ∈ U ∧ v ∈ Y ∧ ‖v‖ = 1 := by
  have h : U ⊓ Y ≠ ⊥ := by
    intro e
    have s := Submodule.finrank_sup_add_finrank_inf_eq U Y
    rw [e] at s
    simp at s
    have := (U ⊔ Y).finrank_le
    omega
  obtain ⟨v,⟨a,b⟩,p⟩ := (U ⊓ Y).ne_bot_iff.mp h
  exact ⟨‖v‖⁻¹ • v,U.smul_mem _ a,Y.smul_mem _ b,norm_smul_inv_norm p⟩

omit [FiniteDimensional ℝ E]
theorem energy {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (v : E) :
    (∑ i, |⟪b i,v⟫|^2) = ‖v‖^2 := by
  rw [← real_inner_self_eq_norm_sq,← b.sum_inner_mul_inner]
  exact sum_congr rfl fun i _ => by rw [sq_abs,pow_two,real_inner_comm v]

theorem charge {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (v : E) (t : ℝ) :
    2 * t * (∑ i, |⟪b i,v⟫|) ≤ ‖v‖^2 + n*t^2 := by
  rw [← energy b,Finset.mul_sum]
  have c : (n:ℝ)*t^2 = ∑ _i : Fin n, t^2 := by simp
  rw [c,← sum_add_distrib]
  exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (|⟪b i,v⟫|-t)]

theorem budget {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (v : E) (d : n = 2500) :
    ∑ i, |⟪b i,v⟫| ≤ 50 * ‖v‖ := by
  by_cases h : v = 0
  · simp [h]
  have p := norm_pos_iff.mpr h
  have q := charge b v (‖v‖/50)
  rw [show (n:ℝ) = 2500 by exact_mod_cast d] at q
  apply le_of_mul_le_mul_left _ p
  nlinarith only [q]

end
end Mesh
