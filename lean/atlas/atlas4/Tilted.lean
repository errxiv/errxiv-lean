import SmoothLink
open scoped RealInnerProductSpace
open RealSpace Set
namespace SlopeBound
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (f : E → ℝ) (g : E → E) (L : ℝ)
def shift (x : E) := f x + L/2 * ‖x‖^2
def tilt (x : E) := g x + L • x
def cap (x : E) := L/2 * ‖x‖^2 - f x
def supportCap := ∀ x, Bridge.Supports (cap f L) x (L • x - g x)

theorem normId (x y : E) : ‖y‖^2 = ‖x‖^2 + 2*⟪x,y-x⟫ + ‖y-x‖^2 := by
  rw [norm_sub_sq_real,inner_sub_right,real_inner_self_eq_norm_sq,real_inner_comm y]
  ring

theorem capRule : upper f g L ↔ supportCap f g L := by
  unfold upper supportCap Bridge.Supports cap
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  rw [inner_sub_left,real_inner_smul_left,normId x y]
  constructor <;> intro h <;> linarith

theorem tiltRule : both f g L ↔
    (∀ x, Bridge.Supports (shift f L) x (tilt g L x)) ∧ upper (shift f L) (tilt g L) (2*L) := by
  rw [bothRule]
  unfold upper down Bridge.Supports shift tilt
  constructor
  · rintro ⟨h,a⟩
    constructor <;> intro x y <;>
      rw [inner_add_left,real_inner_smul_left,normId x y] <;> linarith [h x y,a x y]
  · rintro ⟨h,a⟩
    constructor <;> intro x y <;> have b := h x y <;> have c := a x y <;>
      rw [inner_add_left,real_inner_smul_left,normId x y] at b c <;> linarith

theorem tiltLip (p : 0 < L) : dual (tilt g L) (2*L) ↔ bounded g L := by
  unfold bounded dual tilt
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  rw [add_sub_add_comm,← smul_sub,norm_add_sq_real,inner_add_left,
    real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,
    norm_smul,Real.norm_of_nonneg p.le,← sq_le_sq₀ (norm_nonneg _) (mul_nonneg p.le (norm_nonneg _))]
  constructor <;> intro h <;> linarith

theorem bothLip (p : 0 < L) (d : hasG f g) : both f g L ↔ bounded g L := by
  constructor
  · intro h
    obtain ⟨a,b⟩ := (tiltRule _ _ _).mp h
    exact (tiltLip _ _ p).mp (addIneq _ _ _ (strengthened _ _ _ (by positivity) a b))
  · intro h
    apply (twoAlongRule _ _ _ d).mpr
    intro x y
    exact (abs_real_inner_le_norm _ _).trans
      (by rw [sq,← mul_assoc]; exact mul_le_mul_of_nonneg_right (h _ _) (norm_nonneg _))

theorem signedExample : hasG (fun x : ℝ => -(x^2)) (fun x => -(2*x)) ∧
    upper (fun x : ℝ => -(x^2)) (fun x => -(2*x)) 1 ∧
    ¬ bounded (fun x : ℝ => -(2*x)) 1 := by
  refine ⟨?_,?_,?_⟩
  · intro x
    have h := ((hasDerivAt_id' x).pow 2).neg.hasFDerivAt
    convert h using 1
    all_goals first | rfl | (apply ContinuousLinearMap.ext; intro v; simp)
  · intro x y
    simp [Real.norm_eq_abs]
    nlinarith [sq_nonneg (y-x)]
  · intro h
    have a := h 1 0
    norm_num [Real.norm_eq_abs] at a
end
end SlopeBound
