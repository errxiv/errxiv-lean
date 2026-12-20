import MeshPlane
open MeasureTheory Module Finset Real
open scoped RealInnerProductSpace
namespace Mesh
noncomputable section
variable {E Ω : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (U : Submodule ℝ E) (g : Ω → E)

def width := ∫ a, sSup (scores U (g a)) ∂μ

omit [IsProbabilityMeasure μ] in
theorem mean (p : 0 < finrank ℝ U) :
    width μ U g = ∫ a, ‖U.orthogonalProjection (g a)‖ ∂μ := by
  exact integral_congr_ae (Filter.Eventually.of_forall fun a => (peak U (g a) p).csSup_eq)

def marginal := ∀ u : E, ‖u‖ = 1 → Standard μ (fun a => ⟪u,g a⟫)
omit [IsProbabilityMeasure μ] in
theorem coordinates (h : marginal μ g) (u : U) (p : ‖u‖ = 1) :
    Standard μ (fun a => ⟪u,U.orthogonalProjection (g a)⟫) := by
  simp_rw [U.inner_orthogonalProjection_eq_of_mem_left]
  exact h u p

theorem wide (d : finrank ℝ U = 2500) (h : marginal μ g)
    (ig : Integrable (fun a => ‖U.orthogonalProjection (g a)‖) μ) :
    10 ≤ width μ U g := by
  let b := stdOrthonormalBasis ℝ U
  let f := fun i a => |⟪b i,U.orthogonalProjection (g a)⟫|
  have hv (i) := coordinates μ U g h (b i) (b.orthonormal.1 i)
  have hi : ∀ i ∈ univ, Integrable (f i) μ := fun i _ => (hv i).first
  have le := integral_mono (integrable_finset_sum _ hi) (ig.const_mul 50)
    (fun a => budget b (U.orthogonalProjection (g a)) d)
  rw [integral_finset_sum _ hi,integral_const_mul,← mean μ U g (by omega)] at le
  have low : (∑ _i : Fin (finrank ℝ U), (1/5:ℝ)) ≤ ∑ i, ∫ a, f i a ∂μ :=
    sum_le_sum fun i _ => (moment μ (hv i)).1
  have r := low.trans le
  simp [d] at r
  linarith

theorem thin (d : finrank ℝ U = 2) (h : marginal μ g)
    (ig : Integrable (fun a => ‖U.orthogonalProjection (g a)‖) μ) :
    width μ U g ≤ 3/2 := by
  let b := stdOrthonormalBasis ℝ U
  let f := fun i a => ⟪b i,U.orthogonalProjection (g a)⟫^2
  have hv (i) := coordinates μ U g h (b i) (b.orthonormal.1 i)
  have hi : ∀ i ∈ univ, Integrable (f i) μ := fun i _ => (hv i).second
  have ia := integrable_finset_sum _ hi
  have le := integral_mono (ig.const_mul 2) (ia.add (integrable_const (1:ℝ))) (by
    intro a
    have x := energy b (U.orthogonalProjection (g a))
    simp only [sq_abs] at x
    change 2 * ‖U.orthogonalProjection (g a)‖ ≤ (∑ i, f i a) + 1
    unfold f
    rw [x]
    nlinarith [sq_nonneg (‖U.orthogonalProjection (g a)‖-1)])
  simp only [Pi.add_apply] at le
  rw [integral_add ia (integrable_const (1:ℝ)),integral_finset_sum _ hi,
    integral_const_mul,← mean μ U g (by omega)] at le
  have e : (∑ i, ∫ a, f i a ∂μ) = ∑ _i : Fin (finrank ℝ U), (1:ℝ) :=
    sum_congr rfl fun i _ => (hv i).unit
  rw [e] at le
  simp [d] at le
  linarith
end
end Mesh
