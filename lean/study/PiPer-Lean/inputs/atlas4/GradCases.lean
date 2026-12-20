import ConvexLink
open scoped RealInnerProductSpace
open SlopeBound
namespace GradCases
noncomputable section
def q (a x : ℝ) := a * x^2 / 2
def grad (a x : ℝ) := a * x
theorem deriv (a : ℝ) : hasG (q a) (grad a) := by
  intro x
  have h := ((((hasDerivAt_id' x).pow 2).const_mul a).div_const 2).hasFDerivAt
  unfold q grad
  convert h using 1
  all_goals first | rfl | (apply ContinuousLinearMap.ext; intro v; simp; ring_nf; simp)

theorem cn (a : ℝ) : convex (q a) ↔ 0 ≤ a := by
  rw [gradientRule _ _ (deriv a)]
  constructor
  · intro h
    simpa [grad] using h 0 1
  · intro p x y
    simpa [grad,sq,mul_assoc,← mul_sub,mul_comm,mul_left_comm] using
      mul_nonneg p (sq_nonneg (y-x))

theorem up (a : ℝ) : upper (q a) (grad a) 1 ↔ a ≤ 1 := by
  rw [upperAlong _ _ _ (deriv a)]
  constructor
  · intro h
    simpa [grad] using h 0 1
  · intro p x y
    have h := mul_le_mul_of_nonneg_right p (sq_nonneg (y-x))
    simp [grad,sq_abs]
    linarith

theorem bd (a : ℝ) : bounded (grad a) 1 ↔ |a| ≤ 1 := by
  constructor
  · intro h
    simpa [grad] using h 1 0
  · intro h x y
    unfold grad
    rw [← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

def cube (x : ℝ) := x^3
def dCube (x : ℝ) := 3*x^2
theorem cubic : hasG cube dCube ∧ ¬convex cube ∧ ¬upper cube dCube 1 := by
  have d : hasG cube dCube := by
    intro x
    have h := ((hasDerivAt_id' x).pow 3).hasFDerivAt
    unfold cube dCube
    convert h using 1
    all_goals first | rfl | (apply ContinuousLinearMap.ext; intro v; simp)
  refine ⟨d,?_,?_⟩
  · intro c
    have h := (gradientRule _ _ d).mp c (-1) 0
    norm_num [dCube] at h
  · intro u
    have h := (upperAlong _ _ _ d).mp u 0 1
    norm_num [dCube] at h

def realizes (c u b a : Bool) := ∃ f g : ℝ → ℝ, hasG f g ∧
   (convex f ↔ c) ∧ (upper f g 1 ↔ u) ∧ (bounded g 1 ↔ b) ∧ (dual g 1 ↔ a)
def consistent (c u b a : Bool) := (b → u) ∧ (a → b) ∧ (a ↔ c ∧ u)
theorem profile {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (g : E → E) (L : ℝ) (p : 0 < L) (d : hasG f g) :
    (bounded g L → upper f g L) ∧ (dual g L → bounded g L) ∧
      (dual g L ↔ convex f ∧ upper f g L) :=
  ⟨fun h => descent _ _ _ d (weak _ _ h),dualBound _ _ _ p d,exactCost _ _ _ p d⟩

theorem exactly (c u b a : Bool) : realizes c u b a ↔ consistent c u b a := by
  constructor
  · rintro ⟨f,g,d,e,h,i,j⟩
    have t := profile _ _ 1 one_pos d
    rw [e,h,i,j] at t
    exact t
  · intro h
    have pick (s : ℝ) (hc : 0 ≤ s ↔ c) (hu : s ≤ 1 ↔ u) (hb : |s| ≤ 1 ↔ b) :
        realizes c u b a := by
      refine ⟨q s,grad s,deriv s,(cn _).trans hc,(up _).trans hu,(bd _).trans hb,?_⟩
      rw [exactCost _ _ _ one_pos (deriv _),cn,up,hc,hu]
      exact h.2.2.symm
    cases c <;> cases u <;> cases b <;> cases a <;> simp [consistent] at h
    · obtain ⟨d,n,qx⟩ := cubic
      have t := profile _ _ 1 one_pos d
      exact ⟨cube,dCube,d,by simp [n],by simp [qx],by simp [mt t.1 qx],
        by simp [t.2.2,n]⟩
    · exact pick (-2) (by norm_num) (by norm_num) (by norm_num)
    · exact pick (-1) (by norm_num) (by norm_num) (by norm_num)
    · exact pick 2 (by norm_num) (by norm_num) (by norm_num)
    · exact pick 1 (by norm_num) (by norm_num) (by norm_num)
end
end GradCases
