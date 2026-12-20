import Power
open Sparse
namespace SmallP
noncomputable section
variable {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (A : (I → ℝ) →L[ℝ] F) (k : ℕ)

theorem partialPower {x t p : ℝ} (hx : 0 ≤ x) (_ht : 0 < t) (xt : x ≤ t)
    (hp : 0 < p) (p1 : p ≤ 1) : x*t^(p-1) ≤ x^p := by
  rcases hx.eq_or_lt with rfl|px
  · rw [zero_mul,Real.zero_rpow hp.ne']
  have b := Real.rpow_le_rpow_of_nonpos px xt (sub_nonpos.mpr p1)
  exact (mul_le_mul_of_nonneg_left b px.le).trans (by rw [Real.rpow_sub px,
    Real.rpow_one,mul_div_cancel₀ _ px.ne'])

theorem subadd {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 < p) (p1 : p ≤ 1) :
    (x+y)^p ≤ x^p+y^p := by
  rcases (add_nonneg hx hy).eq_or_lt with eq|h
  · rw [← eq,Real.zero_rpow hp.ne']
    exact add_nonneg (Real.rpow_nonneg hx _) (Real.rpow_nonneg hy _)
  have v := add_le_add (partialPower hx h (by linarith) hp p1)
    (partialPower hy h (by linarith) hp p1)
  rw [← add_mul,Real.rpow_sub h,Real.rpow_one,mul_div_cancel₀ _ h.ne'] at v
  exact v

theorem uniqueRule {p : ℝ} (hp : 0 < p) (p1 : p ≤ 1) : null A k p → exactP A k p := by
  intro h x sx y eq ne
  let s := supp x
  have e := h (y-x) (by rw [map_sub,eq,sub_self]) (sub_ne_zero.mpr ne) s sx
  have cap : mass p x s ≤ mass p y s + mass p (y-x) s := by
    unfold mass
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [Pi.sub_apply]
    have w : |x i| ≤ |y i| + |y i-x i| := by
      simpa using abs_sub (y i) (y i-x i)
    exact (Real.rpow_le_rpow (abs_nonneg _) w hp.le).trans
      (subadd (abs_nonneg _) (abs_nonneg _) hp p1)
  have z (i : I) (hi : i ∈ sᶜ) : x i = 0 := by
    have hn := Finset.mem_compl.mp hi
    exact not_not.mp (fun n => hn ((Sparse.mem x i).mpr n))
  have tail : mass p x sᶜ = 0 := Finset.sum_eq_zero
    (fun i hi => by rw [z i hi,abs_zero,Real.zero_rpow hp.ne'])
  have same : mass p (y-x) sᶜ = mass p y sᶜ :=
    Finset.sum_congr rfl (fun i hi => by rw [Pi.sub_apply,z i hi,sub_zero])
  have split (v : I → ℝ) : mass p v sᶜ + mass p v s = mass p v Finset.univ :=
    Finset.sum_compl_add_sum s _
  linarith [split x,split y]

omit [DecidableEq I] in
theorem returnRule {p : ℝ} (h : exactP A k p) : injective A k := by
  intro x y sx sy eq
  by_contra ne
  exact lt_asymm (h x sx y eq.symm (Ne.symm ne)) (h y sy x eq ne)

theorem earlyRule : eventualNull A k → eventualExact A k := by
  rintro ⟨b,bp,b1,h⟩
  exact ⟨b,bp,b1,fun p hp ps => uniqueRule A k hp (ps.trans b1.le) (h p hp ps)⟩
theorem pickNull : eventualNull A k → oneNull A k := by
  rintro ⟨b,bp,b1,h⟩
  exact ⟨b,bp,b1,h b bp le_rfl⟩
omit [DecidableEq I] in
theorem pickExact : eventualExact A k → oneExact A k := by
  rintro ⟨b,bp,b1,h⟩
  exact ⟨b,bp,b1,h b bp le_rfl⟩
theorem chooseRule : oneNull A k → oneExact A k := by
  rintro ⟨p,hp,p1,h⟩
  exact ⟨p,hp,p1,uniqueRule A k hp p1.le h⟩
omit [DecidableEq I] in
theorem closeRule : oneExact A k → injective A k := by
  rintro ⟨p,_,_,h⟩
  exact returnRule A k h

theorem classification : injective A k ↔ eventualExact A k := by
  constructor
  · intro h
    exact earlyRule A k (powers A k (uniformMargin A k ((sparkRule A k).mpr h)))
  · exact fun h => closeRule A k (pickExact A k h)
end
end SmallP
