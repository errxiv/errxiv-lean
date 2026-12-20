import Threshold
import Extremal
open scoped RealInnerProductSpace
open Uniform Orders
namespace Noisy
noncomputable section
variable {I H : Type} [DecidableEq I] [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
theorem dominate (c w : I → ℝ) (s : Finset I) (a : ℝ)
    (ne : s.Nonempty) (best : Hard.largest c s) (lo : ∀ i, 0 ≤ w i)
    (hi : ∀ i, w i ≤ a) (budget : ∑ i, w i ≤ a*s.card) :
    ∑ i, w i*|c i| ≤ a*M s c := by
  obtain ⟨j,hj,small⟩ := s.exists_min_image (fun i => |c i|) ne
  let d := |c j|
  have left : (∑ i ∈ s, w i*|c i|) - d*(∑ i ∈ s,w i) ≤ a*M s c - d*(a*s.card) := by
    have t : ∑ i ∈ s, w i*(|c i|-d) ≤ ∑ i ∈ s, a*(|c i|-d) :=
      Finset.sum_le_sum fun i hi' => mul_le_mul_of_nonneg_right (hi i) (sub_nonneg.mpr (small i hi'))
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,
      Finset.sum_const,nsmul_eq_mul] at t
    unfold M
    linarith
  have right : ∑ i ∈ sᶜ, w i*|c i| ≤ d*(∑ i ∈ sᶜ,w i) := by
    rw [mul_comm,Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi' => mul_le_mul_of_nonneg_left
      (best j hj i (Finset.mem_compl.mp hi')) (lo i)
  rw [← Finset.sum_add_sum_compl s] at budget ⊢
  linarith [mul_le_mul_of_nonneg_left budget (show 0 ≤ d from abs_nonneg _)]

omit [DecidableEq I] [Fintype I] in
theorem sumMass (s : Finset I) (x : I → ℝ) :
    (M s x)^2 ≤ (s.card:ℝ)*E x s := by
  simpa only [M,E,sq_abs] using sumEstimate s (fun i => |x i|)

variable (a : I → H) {m : ℕ} {B : ℝ}
omit [DecidableEq I] [Fintype I] in
theorem dualMass (b : globalUpper a m (B^2)) (s : Finset I) (hs : s.card ≤ m)
    (v : H) (R : ℝ) (pos : 0 ≤ R) (r : B^2*s.card = R^2) :
    M s (fun i => ⟪a i,v⟫) ≤ R * ‖v‖ := by
  let x : I → ℝ := fun i => if 0 ≤ ⟪a i,v⟫ then 1 else -1
  have et : E x s = s.card := by
    have e (i : I) : (x i)^2 = 1 := by unfold x;split <;> norm_num
    simp [E,e]
  have eq : M s (fun i => ⟪a i,v⟫) = ⟪W a x s,v⟫ := by
    rw [W,sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_smul_left]
    unfold x
    split
    · rename_i h;rw [abs_of_nonneg h,one_mul]
    · rename_i h;rw [abs_of_neg (lt_of_not_ge h),neg_one_mul]
  have t := b s hs x
  rw [et,r] at t
  rw [eq]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    (le_of_sq_le_sq t pos) (norm_nonneg _))

theorem transfer (b : globalUpper a m (B^2)) (hm : 0 < m) (mn : m ≤ Fintype.card I)
    (x : I → ℝ) (t : Finset I) (q R : ℝ) (hq : 0 ≤ q) (hr : 0 ≤ R)
    (sq : B^2*m = R^2) (cap : ∀ i ∈ t, |x i| ≤ q) (mass : M t x ≤ q*m) :
    ‖W a x t‖ ≤ q*R := by
  let v := W a x t
  let c : I → ℝ := fun i => ⟪a i,v⟫
  let w := fun i => if i ∈ t then |x i| else 0
  obtain ⟨s,hs,h⟩ := Hard.existsLargest c m mn
  have eq : (∑ i,w i) = M t x := by simp [w,M,← Finset.sum_filter]
  have low (i : I) : 0 ≤ w i := by unfold w;split <;> simp
  have high (i : I) : w i ≤ q := by unfold w;split <;> first | exact hq | apply cap;assumption
  have d := dominate c w s q (Finset.card_pos.mp (hs.symm ▸ hm)) h low high
    (by rw [eq,hs];exact mass)
  have u := dualMass a b s hs.le v R hr (by rw [hs];exact sq)
  have j : ‖v‖^2 ≤ ∑ i,w i*|c i| := by
    rw [← real_inner_self_eq_norm_sq]
    have p : ⟪v,v⟫ = ∑ i ∈ t,x i*c i := by
      change ⟪∑ i ∈ t,x i • a i,v⟫ = _
      rw [sum_inner];simp only [real_inner_smul_left,c]
    rw [p]
    simp only [w,ite_mul,zero_mul,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    exact Finset.sum_le_sum fun i _ => by rw [← abs_mul];exact le_abs_self _
  have g := j.trans (d.trans (mul_le_mul_of_nonneg_left u hq))
  rw [pow_two,← mul_assoc] at g
  rcases (norm_nonneg v).eq_or_lt with e|p
  · change ‖v‖ ≤ _
    rw [← e];exact mul_nonneg hq hr
  exact (mul_le_mul_iff_of_pos_right p).mp g
end
end Noisy
