import Compression
import SupportPeak
open scoped RealInnerProductSpace
open Orders Finset
namespace Greedy
noncomputable section
variable {I H : Type} [DecidableEq I] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (a : I → H) (T : Finset I) (x : I → ℝ)

def cor (y : H) (i : I) := ⟪a i,y⟫

theorem identify (i : I) (p : i ∈ T) :
    block a T x i = cor a (W a x T) i - x i := by
  simp only [block,centered,sub_mul,sum_sub_distrib,ite_mul,one_mul,zero_mul,
    sum_ite_eq,p,if_true,cor,W,inner_sum,real_inner_smul_right]
  congr 1
  apply sum_congr rfl
  intro j _
  ring

theorem compressed {k : ℕ} {δ : ℝ} (p : 0 ≤ δ) (r : RIP a k δ) (u : T.card ≤ k) :
    E (fun i => cor a (W a x T) i - x i) T ≤ δ^2*E x T := by
  have t := normRule a k δ p ((mixedRule a k δ).mp ((centeredRule a k δ).mp r)) T u x
  exact le_trans (le_of_eq (sum_congr rfl (fun i hi => congrArg (fun z => z^2)
    (identify a T x i hi).symm))) t

omit [DecidableEq I] in
theorem scalar (m : ℝ) (hm : 0 ≤ m) (b c u : ℝ) (h : |c| ≤ |b|) :
    m*u^2 ≤ (m+1)*(m*(c-u)^2+b^2) := by
  have v := mul_le_mul_of_nonneg_left (sq_le_sq.mpr h) (by linarith : 0 ≤ m+1)
  linarith [sq_nonneg (m*(c-u)+c)]

omit [DecidableEq I] in
theorem grouped (p : 0 < T.card) (v : I → ℝ) (b : ℝ) (h : ∀ i ∈ T, |v i| ≤ |b|) :
    E x T ≤ ((T.card:ℝ)+1) * (E (fun i => v i-x i) T + b^2) := by
  have q : (0:ℝ) < T.card := by exact_mod_cast p
  have w := sum_le_sum fun i hi => scalar T.card q.le b (v i) (x i) (h i hi)
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at w
  apply le_of_mul_le_mul_left _ q
  unfold E
  linarith

theorem outside {δ : ℝ} (p : 0 ≤ δ) (r : RIP a (T.card+1) δ) (i : I) (out : i ∉ T) :
    E (fun j => cor a (W a x T) j - x j) T + (cor a (W a x T) i)^2 ≤ δ^2*E x T := by
  let y := fun j => if j = i then (0:ℝ) else x j
  have e (j) (hj : j ∈ T) : y j = x j := if_neg (by rintro rfl; contradiction)
  have t : W a y (insert i T) = W a x T := by
    rw [W,sum_insert out,show y i = 0 by simp [y],zero_smul,zero_add]
    exact sum_congr rfl (fun j hj => by rw [e _ hj])
  have b : E y (insert i T) = E x T := by
    rw [E,sum_insert out,show y i = 0 by simp [y],zero_pow (by decide : 2 ≠ 0),zero_add]
    exact sum_congr rfl (fun j hj => by rw [e _ hj])
  have v := compressed a (insert i T) y p r (by simp [out])
  rw [t,b,E,sum_insert out,show y i = 0 by simp [y],sub_zero,add_comm] at v
  apply le_trans _ v
  apply add_le_add _ le_rfl
  unfold E
  exact sum_le_sum (fun j hj => by rw [e _ hj])

omit [DecidableEq I] in
theorem gapBound {K : ℕ} {δ : ℝ} (p : 0 ≤ δ)
    (h : δ < 1/Real.sqrt ((K:ℝ)+1)) :
    ((K:ℝ)+1)*δ^2 < 1 ∧ δ < 1 := by
  have a : (0:ℝ) < (K:ℝ)+1 := by positivity
  have b := (lt_div_iff₀ (Real.sqrt_pos.mpr a)).mp h
  have t := pow_lt_pow_left₀ b (by positivity) (by decide : 2 ≠ 0)
  rw [mul_pow,Real.sq_sqrt a.le,one_pow,mul_comm] at t
  exact ⟨t,by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) (sq_nonneg δ)]⟩

theorem chooseTrue {δ : ℝ} (p : 0 ≤ δ) (r : RIP a (T.card+1) δ)
    (h : δ < 1/Real.sqrt ((T.card:ℝ)+1)) (en : 0 < E x T)
    (i : I) (best : ∀ j, |cor a (W a x T) j| ≤ |cor a (W a x T) i|) :
    i ∈ T ∧ cor a (W a x T) i ≠ 0 := by
  have u : 0 < T.card := by
    by_contra! e
    rw [Nat.le_zero.mp e |> card_eq_zero.mp] at en
    simp [E] at en
  have d := gapBound p h
  constructor
  · by_contra out
    have high := outside a T x p r i out
    have low := grouped T x u (cor a (W a x T)) (cor a (W a x T) i) (fun j _ => best j)
    have t := low.trans (mul_le_mul_of_nonneg_left high (by positivity))
    rw [← mul_assoc] at t
    exact (not_lt.mpr t) (mul_lt_of_lt_one_left en d.1)
  · intro eq
    have z : W a x T = 0 := by
      have e : ⟪W a x T,W a x T⟫ = 0 := by
        conv_lhs => lhs; unfold W
        rw [sum_inner]
        apply sum_eq_zero
        intro j _
        have t := best j
        rw [eq,abs_zero,abs_nonpos_iff] at t
        rw [real_inner_smul_left,show ⟪a j,W a x T⟫ = 0 from t,mul_zero]
      exact inner_self_eq_zero.mp e
    have t := r T (by omega) x
    rw [Orders.gap,z,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_sub,abs_neg,abs_of_pos en] at t
    exact (not_lt.mpr t) (mul_lt_of_lt_one_left en d.2)

omit [DecidableEq I] in
theorem original (K : ℕ) : 1/(Real.sqrt (K:ℝ)+1) ≤ 1/Real.sqrt ((K:ℝ)+1) := by
  apply one_div_le_one_div_of_le (by positivity)
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity,by nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) K),Real.sqrt_nonneg (K:ℝ)]⟩

end
end Greedy
