import RowPair
open Finset
namespace RowDisk
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
variable (d : I → ℂ) (r : I → ℝ)
theorem diag (p : ∀ i, 0 ≤ r i) (h : twoOnly d r) : ∀ i, d i ≠ 0 := by
  intro i e
  let x : I → ℂ := fun k => if k = i then 1 else 0
  have a : admissible r 0 := by intro k;simpa [rad] using p k
  have v : vanishes d 0 x := by
    intro k
    by_cases nk : k = i
    · subst k; simp [off,e]
    · simp [off,x,nk]
  have z := h 0 a x ⟨i,i,fun k hk _ => by simp [x,hk]⟩ v
  have := congrFun z i
  simp [x] at this

theorem necessary (p : ∀ i, 0 ≤ r i) (h : twoOnly d r) : cassini d r := by
  have dg := diag d r p h
  refine ⟨dg,fun i j n => ?_⟩
  by_contra! bad
  have pd := mul_pos (norm_pos_iff.mpr (dg i)) (norm_pos_iff.mpr (dg j))
  have ri : 0 < r i := pos_of_mul_pos_left (pd.trans_le bad) (p j)
  let t : ℂ := (r i : ℂ) / d i
  have tn : t ≠ 0 := div_ne_zero (by exact_mod_cast ri.ne') (dg i)
  have tj : ‖d j / t‖ ≤ r j := by
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr tn)]
    unfold t
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ri,← mul_div_assoc,
        le_div_iff₀ (norm_pos_iff.mpr (dg i)),mul_comm,mul_comm (r j)]
    exact bad
  let M : I → I → ℂ := fun k l =>
    if k=i then (if l=j then (r i : ℂ) else 0)
    else if k=j then (if l=i then d j/t else 0) else 0
  let x : I → ℂ := fun k => if k=i then t else if k=j then 1 else 0
  have a : admissible r M := by
    intro k
    by_cases ki : k = i
    · subst k; unfold rad; rw [sum_eq_single_of_mem j (by simp [n.symm])]
      · simp [M,abs_of_pos ri]
      · intro l _ e; simp [M,e]
    by_cases kj : k = j
    · subst k; unfold rad;rw [sum_eq_single_of_mem i (by simp [n])]
      · simpa [M,n.symm] using tj
      · intro l _ e; simp [M,n.symm,e]
    · simpa [rad,M,ki,kj] using p k
  have v : vanishes d M x := by
    intro k
    by_cases ki : k = i
    · subst k
      unfold off
      rw [sum_eq_single_of_mem j (by simp [n.symm])]
      · simp [M,x,n.symm,t,mul_div_cancel₀ _ (dg i)]
      · intro l _ e; simp [M,e]
    by_cases kj : k = j
    · subst k
      unfold off
      rw [sum_eq_single_of_mem i (by simp [n])]
      · simp [M,x,n.symm,tn]
      · intro l _ e; simp [M,n.symm,e]
    · simp [off,M,x,ki,kj]
  have z := h M a x ⟨i,j,fun k u w => by simp [x,u,w]⟩ v
  have := congrFun z j
  simp [x,n.symm] at this
end
end RowDisk
