import Experiment
open Real Finset
namespace TensorTail
noncomputable section
theorem tangent (x y : ℝ) : exp x - exp y ≤ (x-y)*exp x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (y-x)) (exp_pos x).le
  rw [← exp_add,sub_add_cancel] at h
  linarith

theorem layer (a : Law) (u B : ℝ) (p : 0 < u) (q : 0 < B)
    (bound : ∀ t, 0 < t → up a t * exp (u*t) ≤ B)
    (s : Finset a.Ω) (start : ℝ) (e : s ⊆ a.s) (l : start ≤ a.M)
    (h : ∀ i ∈ s, 0 < a.X i ∧ start ≤ a.X i) :
    (∑ i ∈ s, a.w i * (exp (u*a.X i)-exp (u*start))) ≤ u * (a.M-start) * B := by
  classical
  induction s using Finset.strongInductionOn generalizing start with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|n
    · rw [sum_empty]
      exact mul_nonneg (mul_nonneg p.le (sub_nonneg.mpr l)) q.le
    obtain ⟨j,hj,m⟩ := s.exists_min_image a.X n
    have d := ih (s.erase j) (erase_ssubset hj) (a.X j) (Subset.trans (erase_subset _ _) e)
      ((le_abs_self _).trans (a.cap j (e hj)))
      (fun i hi => ⟨(h _ (mem_of_mem_erase hi)).1,m _ (mem_of_mem_erase hi)⟩)
    have full : (∑ i ∈ s, a.w i * (exp (u*a.X i)-exp (u*a.X j))) ≤ u * (a.M-a.X j)*B := by
      rw [← sum_erase_add _ _ hj,sub_self,mul_zero,add_zero]
      exact d
    have w : (∑ i ∈ s,a.w i) ≤ up a (a.X j) := by
      rw [up,← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun i hi => mem_filter.mpr ⟨e hi,m _ hi⟩)
        (fun i hi _ => a.prob _ (mem_filter.mp hi).1)
    have wpos : 0 ≤ ∑ i ∈ s, a.w i := sum_nonneg fun i hi => a.prob i (e hi)
    have z := mul_le_mul_of_nonneg_left (tangent (u*a.X j) (u*start)) wpos
    have b := (mul_le_mul_of_nonneg_right w (exp_pos (u*a.X j)).le).trans (bound _ (h j hj).1)
    have r := mul_le_mul_of_nonneg_left b (mul_nonneg p.le (sub_nonneg.mpr (h j hj).2))
    simp only [mul_sub,sum_sub_distrib,← sum_mul] at full ⊢
    linarith

theorem tilted (a : Law) (C u : ℝ) (c : 1 ≤ C) (_p : 0 < u)
    (h : ∀ t, 0 < t → up a t ≤ C*rate a t) :
    ∀ t, 0 < t → up a t * exp (u*t) ≤ C * target a u := by
  intro t v
  apply (mul_le_mul_of_nonneg_right (h _ v) (exp_pos _).le).trans
  rw [mul_assoc,rate,target,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  apply exp_le_exp.mpr
  rw [← le_sub_iff_add_le,div_le_iff₀ a.pos]
  nlinarith [sq_nonneg (a.V*u-4*t)]

theorem linearBound (a : Law) (C u : ℝ) (c : 1 ≤ C) (p : 0 < u)
    (h : ∀ t, 0 < t → up a t ≤ C*rate a t) :
    mgf a u ≤ (1 + u*a.M*C) * target a u := by
  let s := a.s.filter (fun i => 0 < a.X i)
  have b : 0 < target a u := exp_pos _
  have v := layer a u (C*target a u) p (mul_pos (by linarith) b)
    (tilted a C u c p h) s 0 (filter_subset _ _) a.mp
    (fun _ hi => ⟨(mem_filter.mp hi).2,(mem_filter.mp hi).2.le⟩)
  have e : mgf a u - 1 ≤ ∑ i ∈ s, a.w i * (exp (u*a.X i)-exp (u*0)) := by
    rw [mgf,← a.total,← sum_sub_distrib,show s = _ from rfl,sum_filter]
    apply sum_le_sum
    intro i hi
    rw [mul_zero,exp_zero,mul_sub,mul_one]
    split
    · exact le_rfl
    · rename_i n
      exact sub_nonpos.mpr (mul_le_of_le_one_right (a.prob _ hi)
        (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos p.le (le_of_not_gt n))))
  have g : 1 ≤ target a u := one_le_exp_iff.mpr
    (div_nonneg (mul_nonneg a.pos.le (sq_nonneg _)) (by norm_num))
  linarith
end
end TensorTail
