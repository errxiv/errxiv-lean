import MeshWidth
open MeasureTheory Module Real
namespace Mesh
noncomputable section
variable {E Ω A : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (U : Submodule ℝ E) (g : Ω → E) [MeasurableSpace A] (P : Measure A) (Y : A → Submodule ℝ E)

def escape := P.real {a | ¬ ∃ v : E, v ∈ U ∧ v ∈ Y a ∧ ‖v‖ = 1}

theorem trapped (d : ∀ a, finrank ℝ E < finrank ℝ U + finrank ℝ (Y a)) :
    escape U P Y = 0 := by
  have h : {a | ¬ ∃ v : E, v ∈ U ∧ v ∈ Y a ∧ ‖v‖ = 1} = ∅ :=
    Set.eq_empty_of_subset_empty fun a k => False.elim (k (hits U (Y a) (d a)))
  rw [escape,h];simp

theorem positive {t c : ℝ} (q : c ≤ 7/2) (h : 7 ≤ |t|) :
    0 < 1-c*exp (-(t^2)/18) := by
  have p : 49 ≤ t^2 := by nlinarith [sq_abs t]
  rw [neg_div,exp_neg,← div_eq_mul_inv]
  exact sub_pos.mpr ((div_lt_one (exp_pos _)).mpr (by linarith [add_one_le_exp (t^2/18)]))

theorem reversed (d : finrank ℝ E = 2500) (s : finrank ℝ U = 2500)
    (y : ∀ a, finrank ℝ (Y a) = 2499) (h : marginal μ g)
    (ig : Integrable (fun a => ‖U.orthogonalProjection (g a)‖) μ) :
    √1 < width μ U g ∧
    escape U P Y < 1 - 7/2 * exp (-((1/√(1+1)-width μ U g)^2)/18) := by
  have l := wide μ U g s h ig
  rw [trapped U P Y (fun a => by rw [d,s,y];decide),sqrt_one]
  refine ⟨by linarith, positive le_rfl ?_⟩
  have p : 1 ≤ √((1:ℝ)+1) := by rw [Real.le_sqrt (by norm_num) (by norm_num)];norm_num
  have q := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) p
  linarith [neg_le_abs (1/√(1+1)-width μ U g)]

theorem wrongDimension (d : finrank ℝ E = 2500) (s : finrank ℝ U = 2)
    (y : ∀ a, finrank ℝ (Y a) = 2499) (h : marginal μ g)
    (ig : Integrable (fun a => ‖U.orthogonalProjection (g a)‖) μ) :
    width μ U g < √100 - 1/(4 * √100) ∧
    escape U P Y < 1 - 5/2 * exp (-((√100 - 1/(4 * √100)-width μ U g)^2)/18) := by
  have l := thin μ U g s h ig
  have r : √100 = 10 := by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)];norm_num
  rw [trapped U P Y (fun a => by rw [d,s,y];decide),r]
  refine ⟨by linarith, positive (by norm_num) ?_⟩
  linarith [le_abs_self (10 - 1/(4*10)-width μ U g)]


omit [IsProbabilityMeasure μ] in
theorem absolute (d : 0 < finrank ℝ U) :
    (∫ a, sSup (abs '' (scores U (g a))) ∂μ) = width μ U g := by
  rw [mean μ U g d]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro a
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨_,(peak U (g a) d).1,abs_of_nonneg (norm_nonneg _)⟩
  · rintro _ ⟨_,⟨u,p,rfl⟩,rfl⟩
    rw [← U.inner_orthogonalProjection_eq_of_mem_left]
    exact (abs_real_inner_le_norm u _).trans (by rw [p,one_mul])

end
end Mesh
