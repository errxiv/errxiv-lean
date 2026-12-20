import Hilbert
open scoped RealInnerProductSpace
namespace Orders
noncomputable section
variable {I H : Type} [DecidableEq I] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
def E (x : I → ℝ) (s : Finset I) := ∑ i ∈ s, (x i)^2
def W (a : I → H) (x : I → ℝ) (s : Finset I) := ∑ i ∈ s, x i • a i
def gap (a : I → H) (x : I → ℝ) (s : Finset I) := ‖W a x s‖^2 - E x s
def diag (a : I → H) (x : I → ℝ) (s : Finset I) := ∑ i ∈ s, (‖x i • a i‖^2 - (x i)^2)
def RIP (a : I → H) (k : ℕ) (δ : ℝ) :=
  ∀ s : Finset I, s.card ≤ k → ∀ x, |gap a x s| ≤ δ*E x s

theorem eraseSum (f : I → ℝ) (s : Finset I) :
    ∑ i ∈ s, (∑ j ∈ s.erase i, f j) = ((s.card:ℝ)-1) * ∑ i ∈ s, f i := by
  have a := Finset.sum_congr (s₁:=s) (s₂:=s) (f:=fun i => ∑ j ∈ s.erase i, f j)
      (g:=fun i => (∑ j ∈ s, f j) - f i) rfl
      (fun i hi => eq_sub_of_add_eq (Finset.sum_erase_add _ f hi))
  rw [a,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  ring

theorem eraseGap (a : I → H) (x : I → ℝ) (s : Finset I) :
    ∑ i ∈ s, gap a x (s.erase i) = ((s.card:ℝ)-2) * gap a x s + diag a x s := by
  have t : ∑ i ∈ s, ‖W a x (s.erase i)‖^2 =
      ∑ i ∈ s, (‖W a x s‖^2 - 2*⟪W a x s,x i • a i⟫ + ‖x i • a i‖^2) := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    have ew : W a x (s.erase i) = W a x s - x i • a i :=
      eq_sub_of_add_eq (Finset.sum_erase_add _ _ hi)
    rw [ew,norm_sub_sq_real]
  unfold gap E diag
  rw [Finset.sum_sub_distrib,t,eraseSum,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,← inner_sum,Finset.sum_sub_distrib]
  change _ - 2 * ⟪W a x s,W a x s⟫ + _ - _ = _
  rw [real_inner_self_eq_norm_sq]
  ring

theorem pairDiff {a : I → H} {k : ℕ} {δ : ℝ} (hk : 2 ≤ k) (hr : RIP a k δ)
    (x : I → ℝ) (i j : I) (ne : i ≠ j) :
    |‖x i • a i - x j • a j‖^2 - ((x i)^2+(x j)^2)| ≤ δ*((x i)^2+(x j)^2) := by
  let y := fun l => if l=i then x l else -x l
  have small : ({i,j} : Finset I).card ≤ k := by simpa [ne] using hk
  have e := hr _ small y
  simpa [gap,W,E,ne,Ne.symm ne,y,sub_eq_add_neg] using e

theorem pairBound {a : I → H} {k : ℕ} {δ : ℝ} (hk : 2 ≤ k) (hr : RIP a k δ)
    (x : I → ℝ) (s : Finset I) :
    |(s.card:ℝ)*diag a x s - gap a x s| ≤ ((s.card:ℝ)-1)*δ*E x s := by
  let r := fun i j => ‖x i • a i - x j • a j‖^2 - ((x i)^2+(x j)^2)
  have le : |∑ i ∈ s, ∑ j ∈ s.erase i, r i j| ≤
      ∑ i ∈ s, ∑ j ∈ s.erase i, δ*((x i)^2+(x j)^2) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine Finset.sum_le_sum (fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_)
    exact Finset.sum_le_sum fun j hj => pairDiff hk hr x i j (Ne.symm (Finset.mem_erase.mp hj).1)
  have rhs : (∑ i ∈ s, ∑ j ∈ s.erase i, δ*((x i)^2+(x j)^2)) =
      2*(((s.card:ℝ)-1)*δ*E x s) := by
    simp_rw [← Finset.mul_sum,Finset.sum_add_distrib]
    have e : ∑ i ∈ s, ∑ _j ∈ s.erase i, (x i)^2 =
        ∑ i ∈ s, ((s.card:ℝ)-1)*(x i)^2 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem hi,Nat.cast_sub
        (Finset.card_pos.mpr ⟨i,hi⟩),Nat.cast_one]
    rw [e,← Finset.mul_sum,eraseSum]
    unfold E
    ring
  have full (i : I) (hi : i ∈ s) :
      (∑ j ∈ s.erase i,r i j) = (∑ j ∈ s,r i j) + 2*(x i)^2 := by
    have h := Finset.sum_erase_add s (r i) hi
    have self : r i i = -(2*(x i)^2) := by simp [r];ring
    rw [self] at h
    linarith
  have lhs : ∑ i ∈ s, ∑ j ∈ s.erase i, r i j = 2*((s.card:ℝ)*diag a x s - gap a x s) := by
    rw [Finset.sum_congr rfl full]
    unfold r
    simp only [norm_sub_sq_real,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,← inner_sum,← sum_inner]
    unfold diag gap W E
    rw [real_inner_self_eq_norm_sq,Finset.sum_sub_distrib]
    ring
  rw [lhs,rhs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at le
  linarith
end
end Orders
