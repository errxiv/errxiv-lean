import Fused
import Calculus
namespace SoftClip
open Fused Proximal
noncomputable section
def clip (a x : ℝ) := max (-a) (min a x)
theorem relation (f : ℝ → ℝ) :
    (Monotone f ∧ Monotone (fun x => x-f x)) ↔ ScalarExt.increasingLip f := by
  rw [← ScalarExt.inc]
  constructor
  · rintro ⟨p,q⟩ x y h
    have t : x-f x ≤ y-f y := q h
    constructor <;> linarith [p h]
  · intro h
    constructor
    · intro x y e
      obtain ⟨p,q⟩ := h x y e
      linarith
    · intro x y e
      obtain ⟨p,q⟩ := h x y e
      dsimp
      linarith
theorem common {a : ℝ} (ha : 0 ≤ a) :
    ScalarExt.increasingLip (soft a) ∧ Monotone (clip a) := by
  have b : firm (soft a) := by
    intro x y
    have p := threshold ha x (soft a y)
    have q := threshold ha y (soft a x)
    dsimp only at p q
    nlinarith
  have z := (ScalarExt.inc _).mp ((firm_iff _).mp b)
  exact ⟨z,fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)⟩
theorem outside {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    soft a x = 0 ↔ |x| ≤ a := by
  unfold soft
  rw [sub_eq_zero,abs_le]
  constructor
  · intro h
    exact ⟨h.symm ▸ le_max_left _ _,by
      calc x = _ := h
           _ ≤ a := max_le (by linarith) (min_le_left _ _)⟩
  · rintro ⟨h,g⟩
    rw [min_eq_right g,max_eq_right h]
theorem improvement {a x z : ℝ} (ha : 0 ≤ a) (hx : soft a x ≠ 0) (hz : soft a z = 0) :
    a < |x| ∧ |z| ≤ a ∧ |soft a x - soft a z| ≤ |x-z| - (a-|z|) := by
  have p := lt_of_not_ge (mt (outside ha x).mpr hx)
  refine ⟨p,(outside ha z).mp hz,?_⟩
  have h : |sign x| ≤ 1 := by unfold sign;split <;> norm_num;split <;> norm_num
  rw [hz,sub_zero,formula ha,abs_mul,max_eq_left (sub_nonneg.mpr p.le),abs_of_nonneg (sub_nonneg.mpr p.le)]
  have b := abs_add_le (x-z) z
  rw [sub_add_cancel] at b
  nlinarith
end
end SoftClip
