import MeshMoment
open MeasureTheory Filter
namespace MaxGap
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y : Ω → ℝ)
def peak := ∫ w, max (X w) (Y w) ∂μ
def scaled := (∫ w, max (2*X w) (2*Y w) ∂μ) ≤ peak μ X Y
theorem equality (ix : Integrable X μ) (iy : Integrable Y μ)
    (zx : (∫ w, X w ∂μ) = 0) (zy : (∫ w, Y w ∂μ) = 0) :
    peak μ X Y = 0 ↔ X =ᵐ[μ] Y := by
  have im : Integrable (fun w => max (X w) (Y w)) μ := ix.sup iy
  constructor
  · intro p
    unfold peak at p
    have a := (integral_eq_zero_iff_of_nonneg (fun w => sub_nonneg.mpr (le_max_left (X w) (Y w)))
      (im.sub ix)).mp (by rw [integral_sub im ix,p,zx,sub_zero])
    have b := (integral_eq_zero_iff_of_nonneg (fun w => sub_nonneg.mpr (le_max_right (X w) (Y w)))
      (im.sub iy)).mp (by rw [integral_sub im iy,p,zy,sub_zero])
    filter_upwards [a,b] with w e f
    exact (sub_eq_zero.mp e).symm.trans (sub_eq_zero.mp f)
  · intro h
    unfold peak
    rw [← zx]
    apply integral_congr_ae
    filter_upwards [h] with w e
    exact max_eq_left e.ge
theorem tests (ix : Integrable X μ) (iy : Integrable Y μ)
    (zx : (∫ w, X w ∂μ) = 0) : scaled μ X Y ↔ peak μ X Y = 0 := by
  have nonneg : 0 ≤ peak μ X Y := zx.ge.trans (integral_mono ix (ix.sup iy) fun w => le_max_left (X w) (Y w))
  have e (w : Ω) : max (2*X w) (2*Y w) = 2*max (X w) (Y w) := by
    rcases le_total (X w) (Y w) with h|h
    · rw [max_eq_right h,max_eq_right (by linarith)]
    rw [max_eq_left h,max_eq_left (by linarith)]
  unfold scaled
  simp only [e,integral_const_mul]
  change 2*peak μ X Y ≤ peak μ X Y ↔ _
  constructor <;> intro h <;> linarith
theorem pair (ix : Integrable X μ) (iy : Integrable Y μ)
    (zx : (∫ w, X w ∂μ) = 0) (zy : (∫ w, Y w ∂μ) = 0)
    (xx : (∫ w, X w*X w ∂μ) = 1) (xy : (∫ w, X w*Y w ∂μ) = 0) :
    ¬ scaled μ X Y := by
  intro h
  have t := (equality μ X Y ix iy zx zy).mp ((tests μ X Y ix iy zx).mp h)
  have q : (∫ w, X w*X w ∂μ) = ∫ w, X w*Y w ∂μ := by
    apply integral_congr_ae
    filter_upwards [t] with w e
    rw [e]
  linarith
theorem row (X : Bool → Ω → ℝ) (h : ∀ i j, (∫ w, X i w*X j w ∂μ) = if i = j then 1 else 0) :
    (∀ i j, (∫ w, X i w*X j w ∂μ) ≤ ∫ w, (2*X i w)*(2*X j w) ∂μ) ∧
    (∀ i, (∫ w, (X i w)^2 ∂μ) = ∫ w, (X i w)^2 ∂μ) ∧
    (∀ i, (∫ w, (X i w)^2 ∂μ) ≠ ∫ w, (2*X i w)^2 ∂μ) := by
  have t (i j : Bool) : (∫ w, (2*X i w)*(2*X j w) ∂μ) = 4*(if i = j then (1:ℝ) else 0) := by
    rw [← h i j,← integral_const_mul]
    congr 1
    ext;ring
  refine ⟨fun i j => ?_,fun _ => rfl,fun i => ?_⟩
  · rw [h,t]
    split <;> norm_num
  · simp only [pow_two,h,t,if_true]
    norm_num
end
end MaxGap
