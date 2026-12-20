import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
namespace FourRows
noncomputable section
open Real
open scoped Classical
-- Independent 0/1 coefficients, each row has probability 1/4.
def bit (p : Prop) : ℝ := if p then 1 else 0
def prob (P : ℝ → ℝ → Prop) :=
    (bit (P 0 0) + bit (P 0 1) + bit (P 1 0) + bit (P 1 1)) / 4
def coin (P : ℝ → Prop) := (bit (P 0) + bit (P 1))/2
theorem iid (P Q : ℝ → Prop) : prob (fun a b => P a ∧ Q b) = coin P * coin Q := by
  have aux : ∀ p q : Prop, bit (p ∧ q) = bit p * bit q := by
    intros p q
    by_cases h : p <;> simp [bit,h]
  simp only [prob,coin,aux]
  ring
def test (x y a b : ℝ) :=
    |(a*x+b*y)^2 - (x^2+y^2)| ≤ (1/2:ℝ)*(x^2+y^2)
def stable (a b : ℝ) := ∀ x y : ℝ, x=0 ∨ y=0 → test x y a b

theorem small : 2 * exp (-(2048:ℝ)*1*(1/2)^2) < 1/4 := by
  rw [show -(2048:ℝ)*1*(1/2)^2 = -512 by norm_num, exp_neg, ← div_eq_mul_inv]
  apply (div_lt_iff₀ (exp_pos _)).mpr
  linarith [add_one_le_exp 512]

theorem fixed (x y : ℝ) : 1/4 ≤ prob (test x y) := by
  have h (p : Prop) : 0 ≤ bit p := by unfold bit; split <;> norm_num
  unfold prob
  rcases le_total (x^2) (y^2) with l | l
  · have u : test x y 0 1 := by
      unfold test
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg x]
    rw [show bit (test x y 0 1) = 1 by simp [bit,u]]
    linarith [h (test x y 0 0),h (test x y 1 0),h (test x y 1 1)]
  · have u : test x y 1 0 := by
      unfold test
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg y]
    rw [show bit (test x y 1 0) = 1 by simp [bit,u]]
    linarith [h (test x y 0 0),h (test x y 0 1),h (test x y 1 1)]

theorem simultaneous : prob stable = 1/4 := by
  have left (b : ℝ) : ¬stable 0 b := by
    intro h
    have v := h 1 0 (.inr rfl)
    norm_num [test] at v
  have r : ¬stable 1 0 := by
    intro h
    have v := h 0 1 (.inl rfl)
    norm_num [test] at v
  have ok : stable 1 1 := by
    rintro x y (rfl|rfl) <;> simp [test] <;> positivity
  norm_num [prob,bit,left,r,ok]

theorem size :
    2 * (1 * log (42 * exp 1 * 2 / ((1/2)*1)) + log (2/(1/2))) /
      (2048 * (1/2)^2) ≤ 1 := by
  rw [show 42 * exp 1 * 2 / ((1/2)*1) = 168 * exp 1 by ring,
      log_mul (by norm_num) (exp_pos _).ne', log_exp, show (2:ℝ)/(1/2) = 4 by norm_num]
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 168),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]

theorem counter : (∀ x y, 2*exp (-(2048:ℝ)*1*(1/2)^2) ≤ prob (test x y)) ∧
    2 * (1 * log (42 * exp 1 * 2 / ((1/2)*1)) + log (2/(1/2))) /
      (2048 * (1/2)^2) ≤ 1 ∧ prob stable < 1 - 1/2 :=
  ⟨fun x y => small.le.trans (fixed x y),size,by rw [simultaneous];norm_num⟩
-- On the first coordinate two rows fail, a probability of 1/2.
theorem source :
    2*exp (-(2048:ℝ)*1*(1/2)^2) <
      prob (fun a b => (1/2:ℝ)*(1^2+0^2) ≤ |(a*1+b*0)^2 - (1^2+0^2)|) := by
  apply small.trans
  norm_num [prob,bit]

-- Reading the printed bound as uniform for all positive tolerances is impossible.
theorem impossible (c : ℝ) (p : 0 < c) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ 1 < 2*exp (-c*d^2) := by
  let d := 1 / (4*c+2)
  have a : 0 < 4*c+2 := by linarith
  have u : 0 < d := one_div_pos.mpr a
  have v : d < 1 := (div_lt_one a).mpr (by linarith)
  have h : c*d < 1/4 := by
    unfold d
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ a).mpr
    linarith
  refine ⟨d,u,v,?_⟩
  have w : c*d^2 < 1/4 := by
    rw [sq,← mul_assoc]
    exact (mul_lt_of_lt_one_right (mul_pos p u) v).trans h
  linarith [add_one_le_exp (-c*d^2)]
end
end FourRows
