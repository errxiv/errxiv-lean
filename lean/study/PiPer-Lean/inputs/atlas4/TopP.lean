import TailP
open SmallP Sparse
namespace Capacity
noncomputable section
variable {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (A : (I → ℝ) →L[ℝ] F) (k : ℕ) (p : ℝ)
def top := ∀ x, A x = 0 → x ≠ 0 → ∀ s : Finset I, s.card ≤ k → Hard.largest x s →
  mass p x s < mass p x sᶜ

omit [Fintype I] in
theorem selection (hp : 0 < p) (x : I → ℝ) (s : Finset I) (h : Hard.largest x s)
    (t : Finset I) (b : t.card ≤ s.card) : mass p x t ≤ mass p x s := by
  let v := fun i => |x i|^p
  have m : Hard.largest v s := by
    intro i hi j hj
    simp only [v,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    exact Real.rpow_le_rpow (abs_nonneg _) (h _ hi _ hj) hp.le
  have u := Hard.select v s m t b
  simpa only [v,Uniform.M,mass,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)] using u

theorem topRule (hp : 0 < p) : null A k p ↔ top A k p := by
  constructor
  · exact fun h x z e s b _ => h x z e s b
  intro a x z e t b
  obtain ⟨s,c,h⟩ := Hard.existsLargest x t.card (Finset.card_le_univ _)
  have u := selection p hp x s h t c.ge
  have l := a x z e s (c.trans_le b) h
  linarith [split p x t,split p x s]

omit [Fintype I] [DecidableEq I] in
theorem upPower {q a b : ℝ} (aq : 0 ≤ a) (_bp : 0 < b) (ab : a ≤ b)
    (qp : q ≤ p) (pos : 0 < q) : a^p ≤ b^(p-q)*a^q := by
  rcases aq.eq_or_lt with e|e
  · rw [← e,Real.zero_rpow (pos.trans_le qp).ne',Real.zero_rpow pos.ne',mul_zero]
  calc
    _ = a^(p-q)*a^q := by rw [← Real.rpow_add e,sub_add_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow aq ab (sub_nonneg.mpr qp))
      (Real.rpow_nonneg aq _)

theorem monotone {q : ℝ} (qp : q ≤ p) (pos : 0 < q) : null A k p → null A k q := by
  intro h
  apply (topRule A k q pos).mpr
  intro x z e s b m
  have r := h x z e s b
  rcases s.eq_empty_or_nonempty with empty|some
  · rw [empty,Finset.compl_empty]
    simpa [mass] using positive q x e
  obtain ⟨i,hi,u⟩ := s.exists_min_image (fun j => |x j|) some
  have w : 0 < |x i| := by
    apply lt_of_not_ge
    intro bad
    have a : mass p x sᶜ = 0 := Finset.sum_eq_zero fun j hj => by
      have l := le_antisymm ((m i hi j (Finset.mem_compl.mp hj)).trans bad) (abs_nonneg _)
      rw [l,Real.zero_rpow (pos.trans_le qp).ne']
    linarith [nonnegative p x s]
  let c := |x i|^(p-q)
  have left : c*mass q x s ≤ mass p x s := by
    rw [mass,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have pp := w.trans_le (u j hj)
    calc
      _ ≤ |x j|^(p-q)*|x j|^q :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow w.le (u j hj) (sub_nonneg.mpr qp))
          (Real.rpow_nonneg (abs_nonneg _) _)
      _ = _ := by rw [← Real.rpow_add pp,sub_add_cancel]
  have right : mass p x sᶜ ≤ c*mass q x sᶜ := by
    unfold mass
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj =>
      upPower p (abs_nonneg _) w (m i hi _ (Finset.mem_compl.mp hj)) qp pos
  exact lt_of_mul_lt_mul_left (left.trans_lt (r.trans_le right)) (Real.rpow_nonneg w.le _)

def allLower := ∀ q : ℝ, 0 < q → q ≤ p → exactQ A k q
theorem allRule (hp : 0 < p) (p1 : p ≤ 1) : exactQ A k p ↔ allLower A k p := by
  refine ⟨?_,fun h => h p hp le_rfl⟩
  intro h q pos b
  exact (normRule _ _ pos).mp (uniqueRule _ _ pos (b.trans p1)
    (monotone A k p b pos (reverseRule _ _ hp ((normRule _ _ hp).mpr h))))
end
end Capacity
