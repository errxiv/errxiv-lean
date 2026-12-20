import NoProduct
import GaussianTest
open Real Finset
namespace TensorTail
noncomputable section

def longExample := skew 15 64 (by norm_num) (by norm_num)
def positiveSide (a : Law) := centered a ∧ ∀ u : ℝ, 0 < u → mgf a u ≤ target a u

def aux (x : ℝ) := -(15*exp x+exp (-15*x))*exp (-8*x^2)
def slope (x : ℝ) := (16*x*(15*exp x+exp (-15*x)) - 15*(exp x-exp (-15*x)))*exp (-8*x^2)
theorem derivative (x : ℝ) : HasDerivAt aux (slope x) x := by
  have d := (((Real.hasDerivAt_exp x).const_mul 15).add
    (((hasDerivAt_id' x).const_mul (-15)).exp)).neg.mul
    ((((hasDerivAt_id' x).pow 2).const_mul (-8)).exp)
  unfold aux slope
  convert d using 1
  ring

theorem longBound (u : ℝ) (p : 0 < u) :
    15*exp u+exp (-15*u) ≤ 16*exp (8*u^2) := by
  have h : 0 ≤ ∫ x in (0:ℝ)..u,slope x := by
    apply intervalIntegral.integral_nonneg p.le
    intro x e
    unfold slope
    apply mul_nonneg _ (exp_pos _).le
    linarith [tangent x (-15*x),mul_nonneg e.1 (exp_pos (-15*x)).le]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => derivative x)
    (Continuous.intervalIntegrable (by unfold slope;fun_prop) _ _)] at h
  have b : aux 0 = -16 := by norm_num [aux]
  rw [b,aux,neg_mul 8 (u^2),Real.exp_neg,← div_eq_mul_inv] at h
  apply (div_le_iff₀ (exp_pos _)).mp
  rw [neg_div] at h
  linarith

theorem longOk : positiveSide longExample := by
  refine ⟨skewCenter _ _ _ _,fun u p => ?_⟩
  change (∑ b : Bool, (if b then (15:ℝ)/(15+1) else 1/(15+1)) *
    exp (u*(if b then 1 else -15))) ≤ exp (64*u^2/8)
  simp only [Fintype.sum_bool,if_true,Bool.false_eq_true,if_false,mul_one]
  rw [show 64*u^2/8=8*u^2 by ring,show u*(-15)= -15*u by ring]
  linarith [longBound u p]

theorem closed : replicate positiveSide := by
  intro a h
  constructor
  · simp only [centered,combine,sum_product,mul_add]
    have left := h.1
    unfold centered at left
    simp_rw [show ∀ i j, a.w i*a.w j*a.X i = a.w i*a.X i*a.w j by intros;ring,
      show ∀ i j, a.w i*a.w j*a.X j = a.w i*(a.w j*a.X j) by intros;ring]
    simp only [sum_add_distrib,← mul_sum,left,mul_zero,add_zero,a.total,mul_one]
  · intro u p
    rw [multiply,targetProduct]
    have b : 0 ≤ mgf a u := sum_nonneg fun i hi => mul_nonneg (a.prob i hi) (exp_pos _).le
    exact mul_self_le_mul_self b (h.2 u p)

theorem noFlip : replicate positiveSide ∧ upper positiveSide ∧
    ¬bilateral positiveSide ∧ ¬symmetric positiveSide := by
  have t := chernoff positiveSide (fun _ h => h.2)
  have f : ¬bilateral positiveSide := by
    intro b
    have h := b _ longOk 15 (by norm_num)
    change (∑ i : Bool, if 15 ≤ |if i then (1:ℝ) else -15| then
      (if i then (15:ℝ)/(15+1) else 1/(15+1)) else 0) ≤ 2*exp (-(2*15^2)/64) at h
    rw [neg_div,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)] at h
    have c : 2^7 ≤ exp ((2:ℝ)*15^2/64) := by
      have v := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1+1) (Real.add_one_le_exp 1) 7
      rw [← exp_nat_mul] at v
      norm_num at v
      norm_num
      exact v.trans (exp_le_exp.mpr (by norm_num : (7:ℝ) ≤ 225/32))
    norm_num at h
    linarith
  exact ⟨closed,t,f,fun s => f (both _ s t)⟩
end
end TensorTail
