import RowDisk
open Finset
namespace RowDisk
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
variable (d : I → ℂ) (r : I → ℝ)
def admissible (M : I → I → ℂ) := ∀ i, rad M i ≤ r i
def vanishes (M : I → I → ℂ) (x : I → ℂ) := ∀ i, d i * x i = off M x i
def robust := ∀ M, admissible r M → ∀ x, vanishes d M x → x = 0
def twoOnly := ∀ M, admissible r M → ∀ x,
    (∃ i j, ∀ k, k ≠ i → k ≠ j → x k = 0) → vanishes d M x → x = 0
def cassini := (∀ i, d i ≠ 0) ∧ ∀ i j, i ≠ j → r i * r j < ‖d i‖ * ‖d j‖
theorem test : robust d r → twoOnly d r := fun h M a x _ => h M a x

theorem force (h : cassini d r) : robust d r := by
  intro M a x v
  by_contra ne
  obtain ⟨i,p,top⟩ := peak x ne
  have hr : ∀ j, 0 ≤ r j :=
    fun j => le_trans (sum_nonneg fun _ _ => norm_nonneg _) (a j)
  have b (j : I) (c : ℝ) (hc : 0 ≤ c) (q : ∀ k, k ≠ j → ‖x k‖ ≤ c) :
      ‖d j‖ * ‖x j‖ ≤ r j * c := by
    rw [← norm_mul, v j]
    exact (estimate M x j c q).trans (mul_le_mul_of_nonneg_right (a j) hc)
  have pos := mul_pos (norm_pos_iff.mpr (h.1 i)) p
  have alt : ∃ j, j ≠ i ∧ 0 < ‖x j‖ := by
    by_contra! no
    have u := b i 0 le_rfl no
    rw [mul_zero] at u
    exact (not_lt_of_ge u) pos
  obtain ⟨k,nk,pk⟩ := alt
  obtain ⟨j,hj,sec⟩ := (univ.erase i).exists_max_image (fun l => ‖x l‖)
    ⟨k,mem_erase.mpr ⟨nk,mem_univ _⟩⟩
  have sm (l : I) (nl : l ≠ i) : ‖x l‖ ≤ ‖x j‖ :=
    sec l (mem_erase.mpr ⟨nl,mem_univ _⟩)
  have sj := pk.trans_le (sm k nk)
  have s := b i _ sj.le sm
  have t := b j _ p.le (fun l _ => top l)
  have u := mul_le_mul s t (by positivity) (mul_nonneg (hr i) sj.le)
  apply (not_lt_of_ge u)
  convert mul_lt_mul_of_pos_right (h.2 i j (Ne.symm (mem_erase.mp hj).1)) (mul_pos p sj) using 1 <;> ring
end
end RowDisk
