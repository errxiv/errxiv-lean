import SlopeBound
open scoped RealInnerProductSpace
open Set RealSpace
namespace SlopeBound
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (f : E → ℝ) (g : E → E) (L : ℝ)
def dual := ∀ x y, ‖g x-g y‖^2 ≤ L * ⟪g x-g y,x-y⟫
def strong := ∀ x y, ‖g x-g y‖^2 ≤ 2*L*(f x-f y-⟪g y,x-y⟫)
def down := ∀ x y, f x + ⟪g x,y-x⟫ - L/2*‖y-x‖^2 ≤ f y
def both := ∀ x y, |f y - f x - ⟪g x,y-x⟫| ≤ L/2*‖y-x‖^2
def twoAlong := ∀ x y, |⟪g y-g x,y-x⟫| ≤ L * ‖y-x‖^2
def scaled (x : E) := L⁻¹ • g x

theorem upperAlong (d : hasG f g) : upper f g L ↔ along g L := by
  refine ⟨?_,descent _ _ _ d⟩
  intro h x y
  have a := h x y
  have b := h y x
  rw [← neg_sub y x,inner_neg_right,norm_neg] at b
  rw [inner_sub_left]
  linarith

theorem strengthened (hL : 0 < L) (s : ∀ x, Bridge.Supports f x (g x))
    (a : upper f g L) : strong f g L := by
  let F := fun x => L⁻¹ * f x
  have t (x : E) : Bridge.Supports F x (scaled g L x) := by
    intro z
    unfold F scaled
    rw [real_inner_smul_left,← mul_add]
    exact mul_le_mul_of_nonneg_left (s x z) (by positivity)
  have b : Bridge.Upper F (scaled g L) := by
    intro x z
    unfold F scaled
    rw [real_inner_smul_left,← mul_add,inv_mul_eq_div,inv_mul_eq_div]
    apply le_of_mul_le_mul_left _ hL
    rw [mul_div_cancel₀ _ hL.ne',mul_add,mul_div_cancel₀ _ hL.ne']
    linarith [a x z]
  intro x y
  have r := Bridge.lower F _ t b x y
  unfold F scaled at r
  rw [real_inner_smul_left,← smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hL).le] at r
  have t := mul_le_mul_of_nonneg_left r (sq_nonneg L)
  rw [mul_pow,inv_pow] at t
  simp only [mul_add,← mul_assoc] at t
  have a1 : L^2 * L⁻¹ = L := by rw [sq,mul_assoc,mul_inv_cancel₀ hL.ne',mul_one]
  have a2 : L^2 * (L^2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hL.ne')
  rw [← mul_div_assoc,← mul_assoc _ (L^2)⁻¹,a2] at t
  simp only [a1] at t
  linarith

theorem addIneq : strong f g L → dual g L := by
  intro a x y
  have h := a x y
  have b := a y x
  rw [← neg_sub x y,inner_neg_right,norm_sub_rev (g y)] at b
  rw [inner_sub_left]
  linarith

theorem dualFirm (hL : 0 < L) : dual g L ↔ Firm (scaled g L) := by
  unfold scaled
  rw [Bridge.scale _ _ (inv_pos.mpr hL)]
  exact forall_congr' fun _ => forall_congr' fun _ => (inv_mul_le_iff₀ hL).symm

theorem lipScale (hL : 0 < L) : Lip (scaled g L) ↔ bounded g L := by
  unfold Lip bounded scaled
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hL).le,inv_mul_le_iff₀ hL]

theorem coco (hL : 0 < L) (d : hasG f g) (c : ConvexOn ℝ univ f) :
    bounded g L ↔ dual g L := by
  refine ⟨fun a => addIneq _ _ _ (strengthened _ _ _ hL (supports _ _ d c)
    (descent _ _ _ d (weak _ _ a))),?_⟩
  exact fun a => (lipScale _ _ hL).mp (lip _ ((energy _).mp ((dualFirm _ _ hL).mp a)))

theorem negative (d : hasG f g) : hasG (fun x => -f x) (fun x => -g x) := by
  intro x
  simpa using (d x).neg

theorem bothRule : both f g L ↔ upper f g L ∧ down f g L := by
  constructor
  · intro a
    constructor <;> intro x y <;> have q := abs_le.mp (a x y) <;> linarith
  · rintro ⟨a,b⟩ x y
    exact abs_le.mpr ⟨by linarith [b x y],by linarith [a x y]⟩

theorem twoAlongRule (d : hasG f g) : both f g L ↔ twoAlong g L := by
  have a := upperAlong _ _ L d
  have b := upperAlong _ _ L (negative _ _ d)
  rw [bothRule]
  constructor
  · rintro ⟨u,l⟩ x y
    have v : upper (fun x => -f x) (fun x => -g x) L := by
      intro i j
      rw [inner_neg_left]
      linarith [l i j]
    have w := b.mp v x y
    simp only [neg_sub_neg,← neg_sub (g y),inner_neg_left] at w
    exact abs_le.mpr ⟨by linarith,a.mp u x y⟩
  · intro h
    refine ⟨a.mpr (fun x y => (abs_le.mp (h x y)).2),?_⟩
    have v : along (fun x => -g x) L := by
      intro x y
      rw [neg_sub_neg,← neg_sub (g y),inner_neg_left]
      linarith [(abs_le.mp (h x y)).1]
    intro x y
    have w := b.mpr v x y
    rw [inner_neg_left] at w
    linarith
end
end SlopeBound
