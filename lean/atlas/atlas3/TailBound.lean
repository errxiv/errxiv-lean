import Attain
open Uniform Fibres
namespace Shrink
noncomputable section
variable {n : ℕ}
theorem coordinate (x h r : ℝ) (_r0 : 0 ≤ r) (r1 : r ≤ 1) (z : |x| ≤ r*|h|) :
    |x+r*h| = |x+h| - (1-r)*|h| := by
  rcases le_total 0 h with e|e
  · rw [abs_of_nonneg e] at z ⊢
    have a := (abs_le.mp z).1
    rw [abs_of_nonneg (show 0 ≤ x+r*h by linarith),
      abs_of_nonneg (show 0 ≤ x+h by nlinarith)]
    ring
  · rw [abs_of_nonpos e] at z ⊢
    have a := (abs_le.mp z).2
    rw [abs_of_nonpos (show x+r*h ≤ 0 by linarith),
      abs_of_nonpos (show x+h ≤ 0 by nlinarith)]
    ring

theorem descent (x h : V n) (s : Finset (Fin n)) (r : ℝ)
    (r0 : 0 ≤ r) (r1 : r < 1) (z : ∀ i ∈ sᶜ, |x i| ≤ r*|h i|)
    (gap : M s h < M sᶜ h) : loss (x+r • h) < loss (x+h) := by
  have lo : M s (x+r • h) ≤ M s (x+h)+(1-r)*M s h := by
    unfold M
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have b := abs_sub (x i+h i) ((1-r)*h i)
    rw [abs_mul,abs_of_pos (sub_pos.mpr r1),show x i+h i-(1-r)*h i=x i+r*h i by ring] at b
    exact b
  have hi : M sᶜ (x+r • h) = M sᶜ (x+h) - (1-r)*M sᶜ h := by
    unfold M
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i hi => coordinate (x i) (h i) r r0 r1.le (z i hi))
  unfold loss
  rw [← Uniform.split s,← Uniform.split s (x+h)]
  linarith [mul_lt_mul_of_pos_left gap (sub_pos.mpr r1)]

theorem tail (x h : V n) (s : Finset (Fin n)) (d : ℝ) (hd : 0 < d)
    (lower : ∀ i ∈ sᶜ, d ≤ |h i|) (gap : M s h < M sᶜ h)
    (opt : ∀ r : ℝ, loss (x+h) ≤ loss (x+r • h)) : d ≤ M sᶜ x := by
  by_contra! a
  have b := Uniform.nonneg sᶜ x
  have t := descent x h s (M sᶜ x/d) (div_nonneg b hd.le) ((div_lt_one hd).mpr a) (by
    intro i hi
    have l : |x i| ≤ M sᶜ x := Finset.single_le_sum (f:=fun j => |x j|)
      (fun _ _ => abs_nonneg _) hi
    exact l.trans (by
      calc
        _ = M sᶜ x/d*d := (div_mul_cancel₀ _ hd.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (lower i hi) (div_nonneg b hd.le))) gap
  exact not_le.mpr t (opt _)
end
end Shrink
