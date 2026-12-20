import Proximal
namespace Fused
noncomputable section
open Proximal
def sign (x : ℝ) := if x < 0 then (-1:ℝ) else if 0 < x then 1 else 0
def soft (a x : ℝ) := x - max (-a) (min a x)
theorem formula {a : ℝ} (h : 0 ≤ a) (x : ℝ) :
    soft a x = sign x * max (|x|-a) 0 := by
  unfold soft
  rcases lt_trichotomy x 0 with e|e|e
  · rw [sign,if_pos e,abs_of_neg e,min_eq_right (by linarith)]
    rcases le_total x (-a) with l|l
    · rw [max_eq_left l,max_eq_left (by linarith)];ring
    · rw [max_eq_right l,max_eq_right (by linarith)];ring
  · subst x;simp [sign,h]
  · rw [sign,if_neg (not_lt.mpr e.le),if_pos e,abs_of_pos e]
    rcases le_total a x with l|l
    · rw [min_eq_left l,max_eq_right (by linarith),max_eq_left (by linarith)];ring
    · rw [min_eq_right l,max_eq_right (by linarith),max_eq_right (by linarith)];ring

theorem threshold {a : ℝ} (h : 0 ≤ a) : certificate (fun t => a*|t|) (soft a) := by
  intro x z
  change a * |soft a x| + (x-soft a x)*(z-soft a x) ≤ a * |z|
  unfold soft
  by_cases hi : a ≤ x
  · rw [min_eq_left hi,max_eq_right (by linarith),abs_of_nonneg (sub_nonneg.mpr hi)]
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self z) h]
  rw [min_eq_right (le_of_not_ge hi)]
  rcases le_total x (-a) with l|l
  · rw [max_eq_left l,abs_of_nonpos (sub_nonpos.mpr l)]
    nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs z) h]
  rw [max_eq_right l,sub_self,abs_zero]
  have e : |x| ≤ a := abs_le.mpr ⟨l,le_of_not_ge hi⟩
  have b : x*z ≤ a*|z| := (le_abs_self (x*z)).trans (by rw [abs_mul];exact mul_le_mul_of_nonneg_right e (abs_nonneg z))
  simpa using b

variable {I J : Type}
structure Graph (I J : Type) where
  src : J → I
  dst : J → I
  w : J → ℝ
  pos : ∀ j, 0 ≤ w j
variable [Fintype J] (g : Graph I J)
def tv (x : I → ℝ) := ∑ j, g.w j * |x (g.src j)-x (g.dst j)|
def preserves (P : ℝ → ℝ) := ∀ x y, |x-y| = |P x-P y| + |(x-P x)-(y-P y)|
def splits (P : ℝ → ℝ) := ∀ (V E : Type) [Fintype E] (q : Graph V E) (x : V → ℝ),
  tv q x = tv q (P ∘ x) + tv q (x-P ∘ x)
theorem scalar (P : ℝ → ℝ) : intervals P ↔ preserves P := by
  constructor
  · intro h x y
    rcases le_total x y with e|e
    · obtain ⟨l,u⟩ := h _ _ e
      rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
      linarith
    · obtain ⟨l,u⟩ := h _ _ e
      rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]
      linarith
  · intro h x y e
    have b := h y x
    rw [abs_of_nonneg (sub_nonneg.mpr e)] at b
    constructor <;> linarith [neg_le_abs (P y-P x),le_abs_self (P y-P x),
      neg_le_abs ((y-P y)-(x-P x)),le_abs_self ((y-P y)-(x-P x))]

theorem lift (P : ℝ → ℝ) : preserves P ↔ splits P := by
  constructor
  · intro h V E inst q x
    unfold tv
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [h, mul_add]
    rfl
  · intro h x y
    let q : Graph Bool Unit := ⟨fun _ => false,fun _ => true,fun _ => 1,fun _ => zero_le_one⟩
    have e := h Bool Unit q (fun i => if i then y else x)
    simpa [q,tv] using e

theorem bridge (P : ℝ → ℝ) : firm P ↔ splits P :=
  (firm_iff P).trans ((scalar P).trans (lift P))
theorem subadd (x y : I → ℝ) : tv g (x+y) ≤ tv g x + tv g y := by
  unfold tv
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_add,Pi.add_apply,Pi.add_apply,add_sub_add_comm]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (g.pos j)
end
end Fused
