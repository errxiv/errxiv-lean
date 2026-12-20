import Tilted
open scoped RealInnerProductSpace
open Set RealSpace
namespace SlopeBound
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (f : E → ℝ) (g : E → E) (L : ℝ)
def minor := ∀ x, Bridge.Supports f x (g x)
def increasing := ∀ x y, 0 ≤ ⟪g y - g x,y-x⟫
def convex := ConvexOn ℝ univ f

theorem tangents : minor f g → convex f := by
  intro h
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b na nb eq
  let z := a • x + b • y
  have tx := mul_le_mul_of_nonneg_left (h z x) na
  have ty := mul_le_mul_of_nonneg_left (h z y) nb
  have e : a * ⟪g z,x-z⟫ + b * ⟪g z,y-z⟫ = 0 := by
    rw [← real_inner_smul_right,← real_inner_smul_right,← inner_add_right,
      smul_sub,smul_sub,sub_add_sub_comm,← add_smul,eq,one_smul]
    change ⟪g z,z-z⟫ = 0
    rw [sub_self,inner_zero_right]
  change f z ≤ a * f x + b * f y
  linarith [congrArg (fun r : ℝ => r * f z) eq]

theorem increasingRule : minor f g → increasing g := by
  intro h x y
  have a := h y x
  rw [← neg_sub y x,inner_neg_right] at a
  rw [inner_sub_left]
  linarith [h x y]

theorem lowerRule (d : hasG f g) : increasing g → minor f g := by
  intro h x y
  have a : along (fun x => -g x) 0 := by
    intro u v
    rw [neg_sub_neg,← neg_sub (g v),inner_neg_left,zero_mul]
    exact neg_nonpos.mpr (h u v)
  have b := descent _ _ _ (negative _ _ d) a x y
  rw [inner_neg_left] at b
  linarith

theorem gradientRule (d : hasG f g) : convex f ↔ increasing g :=
  ⟨fun a => increasingRule _ _ (supports _ _ d a),fun b => tangents _ _ (lowerRule _ _ d b)⟩

theorem dualConvex (p : 0 < L) (d : hasG f g) : dual g L → convex f := by
  intro a
  apply (gradientRule _ _ d).mpr
  intro x y
  apply nonneg_of_mul_nonneg_right _ p
  exact (sq_nonneg _).trans (a y x)

theorem exactCost (p : 0 < L) (d : hasG f g) :
    dual g L ↔ convex f ∧ upper f g L := by
  constructor
  · intro a
    have c := dualConvex _ _ _ p d a
    exact ⟨c,descent _ _ _ d (weak _ _ ((coco _ _ _ p d c).mpr a))⟩
  · rintro ⟨c,h⟩
    exact addIneq _ _ _ (strengthened _ _ _ p (supports _ _ d c) h)

theorem fullRule (p : 0 < L) (d : hasG f g) :
    dual g L ↔ strong f g L :=
  ⟨fun a => strengthened _ _ _ p (supports _ _ d (dualConvex _ _ _ p d a))
    (((exactCost _ _ _ p d).mp a).2),addIneq _ _ _⟩

theorem dualBound (p : 0 < L) (d : hasG f g) : dual g L → bounded g L :=
  fun a => (coco _ _ _ p d (dualConvex _ _ _ p d a)).mpr a
end
end SlopeBound
