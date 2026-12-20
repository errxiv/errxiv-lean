import BitBalance
open Finset Real
namespace Sampling
noncomputable section
variable {X : Type} [Fintype X] (w : X → ℝ) (f : X → ℝ) (B u : ℝ)
def weight {m : ℕ} (s : Fin m → X) := ∏ i, w (s i)
def total {m : ℕ} (s : Fin m → X) := ∑ i, f (s i)
theorem series (x : ℝ) (h : x ≤ 1/2) : exp x ≤ 1 + x + 2 * x^2 := by
  have e : (1-x)*exp x ≤ 1 := by
    have a := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
    rw [← exp_add,neg_add_cancel,exp_zero] at a
    linarith
  apply le_of_mul_le_mul_left _ (show 0 < 1-x by linarith)
  linarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1-2*x by linarith)]

theorem mgf (p : ∀ x, 0 ≤ w x) (h : ∑ x, w x = 1)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ B) (av : ∑ x, w x*f x = 1)
    (hu : u * B ≤ 1/2) :
    ∑ x, w x * exp (u*f x) ≤ exp (u+2*u^2*B) := by
  have c (x) : w x * exp (u*f x) ≤ w x + (u+2*u^2*B)*(w x*f x) := by
    have b : u*f x ≤ 1/2 := by
      rcases le_total u 0 with l | l
      · exact (mul_nonpos_of_nonpos_of_nonneg l (hf x).1).trans (by norm_num)
      · exact (mul_le_mul_of_nonneg_left (hf x).2 l).trans hu
    have a := series (u*f x) b
    have j := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hf x).2 (hf x).1) (sq_nonneg u)
    have t : exp (u*f x) ≤ 1+(u+2*u^2*B)*f x := by linarith
    linarith [mul_le_mul_of_nonneg_left t (p x)]
  have e := sum_le_sum (s:=univ) (fun x _ => c x)
  rw [sum_add_distrib,← mul_sum,h,av,mul_one] at e
  linarith [add_one_le_exp (u+2*u^2*B)]

theorem joint (m : ℕ) (p : ∀ x, 0 ≤ w x) (h : ∑ x, w x = 1)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ B) (av : ∑ x, w x*f x = 1)
    (hu : u * B ≤ 1/2) :
    (∑ s : Fin m → X, weight w s * exp (u * total f s)) ≤ exp (m*(u+2*u^2*B)) := by
  have a := pow_le_pow_left₀ (sum_nonneg fun x _ => mul_nonneg (p x) (exp_pos _).le)
    (mgf w f B u p h hf av hu) m
  rw [← exp_nat_mul] at a
  have b := Fintype.prod_sum (fun (_ : Fin m) (x : X) => w x * exp (u*f x))
  simp only [prod_const,card_univ,Fintype.card_fin,prod_mul_distrib,← exp_sum,← mul_sum] at b
  rw [b] at a
  exact a

theorem mass (m : ℕ) (h : ∑ x, w x = 1) : ∑ s : Fin m → X, weight w s = 1 := by
  simpa [weight,h] using (Fintype.prod_sum (fun (_ : Fin m) (x : X) => w x)).symm
end
end Sampling
