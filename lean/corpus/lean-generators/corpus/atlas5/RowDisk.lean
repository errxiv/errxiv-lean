import CircleGrid
open Finset
namespace RowDisk
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
def rad (M : I → I → ℂ) (i : I) := ∑ j ∈ univ.erase i, ‖M i j‖
def off (M : I → I → ℂ) (x : I → ℂ) (i : I) := ∑ j ∈ univ.erase i, M i j * x j
theorem estimate (M : I → I → ℂ) (x : I → ℂ) (i : I) (c : ℝ)
    (h : ∀ j, j ≠ i → ‖x j‖ ≤ c) : ‖off M x i‖ ≤ rad M i * c := by
  unfold off rad
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h j (mem_erase.mp hj).1) (norm_nonneg _)
omit [DecidableEq I] in
theorem peak (x : I → ℂ) (e : x ≠ 0) : ∃ i, 0 < ‖x i‖ ∧ ∀ j, ‖x j‖ ≤ ‖x i‖ := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp e
  obtain ⟨i,_,hi⟩ := univ.exists_max_image (fun j => ‖x j‖) ⟨k,mem_univ _⟩
  exact ⟨i,lt_of_lt_of_le (norm_pos_iff.mpr hk) (hi k (mem_univ _)),fun j => hi j (mem_univ _)⟩
theorem common (M : I → I → ℂ) (x : I → ℂ) (e : x ≠ 0) (z : ℂ)
    (h : ∀ i, ∑ j, M i j * x j = z * x i) : ∃ i, ‖z - M i i‖ ≤ rad M i := by
  obtain ⟨i,hi,m⟩ := peak x e
  refine ⟨i,le_of_mul_le_mul_right ?_ hi⟩
  have q : (z - M i i) * x i = off M x i := by
    rw [sub_mul,← h i,← add_sum_erase univ (fun j => M i j * x j) (mem_univ i)]
    unfold off
    ring
  rw [← norm_mul,q]
  exact estimate M x i _ fun j _ => m j
end
end RowDisk
