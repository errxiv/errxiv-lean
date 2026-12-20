import Constants
import RangeCost
open TwoAtoms Real
namespace Shifted
noncomputable section
def printed (u : ℝ) := exp (-((u-1)^2)/4)
def clipped (u : ℝ) := exp (-(max (u-1) 0)^2/4)
def loose (u : ℝ) := exp (-(u^2)/8+1/4)
theorem counter :
    mean X = 0 ∧ (∀ b, |X b| ≤ 1) ∧ mean (fun b => (X b)^2) = 1 ∧
    ∀ t : ℝ, 0 < t → t < 1 → tail t = 1 ∧ printed t < tail t := by
  refine ⟨separation.1,separation.2.1,separation.2.2.1,fun t _ a => ?_⟩
  have e : tail t = 1 := by simp [tail,X,mean,a.le]
  rw [e]
  refine ⟨rfl,exp_lt_one_iff.mpr ?_⟩
  nlinarith [sq_pos_of_ne_zero (show t-1 ≠ 0 by linarith)]

theorem low (u : ℝ) (b : u ≤ 1) : clipped u = 1 := by
  simp [clipped,max_eq_right (sub_nonpos.mpr b)]
theorem high (u : ℝ) (b : 1 ≤ u) : clipped u = printed u := by
  rw [clipped,max_eq_left (sub_nonneg.mpr b),printed]
theorem relaxation (u : ℝ) (p : 0 ≤ u) : clipped u ≤ loose u := by
  rcases le_total u 1 with b|b
  · rw [low _ b,loose,one_le_exp_iff];nlinarith
  · rw [high _ b,loose,printed,exp_le_exp];nlinarith [sq_nonneg (u-2)]
theorem pad (n u : ℝ) (h : 2 ≤ n) (p : 0 ≤ u) (q : u ≤ 1) :
    1 ≤ n * printed u := by
  have e : 3/4 ≤ printed u := by
    unfold printed
    apply le_trans _ (Real.add_one_le_exp _)
    nlinarith
  nlinarith

theorem repair (P : ℝ → ℝ) (b : ∀ u, P u ≤ 1) (a : ℝ) :
    (∀ u, 1 ≤ u → u ≤ a → P u ≤ printed u) ↔
    ∀ u, 0 ≤ u → u ≤ a → P u ≤ clipped u := by
  constructor
  · intro t u _ hu
    rcases le_total u 1 with z|z
    · rw [low _ z];exact b u
    · rw [high _ z];exact t u z hu
  · intro t u h v
    rw [← high _ h]
    exact t u (zero_le_one.trans h) v

-- A random row chosen uniformly from the two coordinate axes, m=s=1, μ=2.
def row (b : Bool) (i : Fin 2) := if i = (if b then 0 else 1) then √2 else 0
theorem iso (i j : Fin 2) :
    mean (fun b => row b i * row b j) = if i=j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [mean,row,Real.mul_self_sqrt]
theorem cap (b : Bool) (i : Fin 2) : (row b i)^2 ≤ 2 := by
  unfold row;split_ifs <;> norm_num

theorem fixedVector :
    (∀ b, |row b 0 * row b 0 - 1| = 1) ∧
    printed ((1/2)*√(1/(2*1))) < 1 := by
  constructor
  · intro b;cases b <;> norm_num [row,Real.mul_self_sqrt]
  · have e : √((1:ℝ)/(2*1)) < 1 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/(2*1))]
    rw [printed,exp_lt_one_iff]
    nlinarith [sq_pos_of_ne_zero (show (1/2)*√((1:ℝ)/(2*1))-1 ≠ 0 by linarith)]

open scoped RealInnerProductSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
def sample (w : Fin 4 → H) (i : Fin 4) (x : H) := (4*⟪w i,x⟫) • w i

theorem basisCounter (w : Fin 4 → H) (e : ∀ i j, ⟪w i,w j⟫ = if i=j then 1 else 0)
    (P : H →ₗ[ℝ] H) (a : P (w 0) = w 0) :
    (∀ i, (1/2)*‖w 0‖ ≤ ‖P (sample w i (w 0))-w 0‖) ∧
    exp (-((1/2-√(2*2/(1/2)))^2)*(1/2)/(8*2)) < 1 := by
  constructor
  · intro i
    by_cases z : i = 0
    · subst i
      rw [sample,e,if_pos rfl,mul_one,map_smul,a,show (4:ℝ) • w 0-w 0 = (4-1:ℝ) • w 0 by rw [sub_smul,one_smul],norm_smul]
      rw [Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4-1)]
      linarith [norm_nonneg (w 0)]
    · rw [sample,e,if_neg z,mul_zero,zero_smul,map_zero,zero_sub,norm_neg]
      linarith [norm_nonneg (w 0)]
  · rw [exp_lt_one_iff]
    have t : 1/2 - √((2:ℝ)*2/(1/2)) ≠ 0 := by
      intro h
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2*2/(1/2))]
    linarith [sq_pos_of_ne_zero t]
end
end Shifted
