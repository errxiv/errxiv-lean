import RankOne
open Finset
namespace ColumnBound
noncomputable section
variable {I E 𝕜 : Type} [Fintype I] [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
   (A : (I → 𝕜) →ₗ[𝕜] E) (b : ℝ)
def test := ∀ x : I → 𝕜, ‖A x‖ ≤ b * ∑ i, ‖x i‖
def ball := ∀ x : I → 𝕜, (∑ i, ‖x i‖) ≤ 1 → ‖A x‖ ≤ b
variable [DecidableEq I]
def axis := ∀ i : I, ‖A (Pi.single i 1)‖ ≤ b
theorem unit (i : I) : ∑ j, ‖(Pi.single i (1:𝕜) : I → 𝕜) j‖ = 1 := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ ne
    simp [Pi.single_eq_of_ne ne]
  · simp
theorem radial : axis A b → test A b := by
  intro h x
  have q : (∑ i, x i • (Pi.single i (1:𝕜) : I → 𝕜)) = x := by
    ext j
    simp only [Finset.sum_apply,Pi.smul_apply]
    rw [sum_eq_single j]
    · simp
    · intro i _ ne
      simp [Pi.single_eq_of_ne (Ne.symm ne)]
    · simp
  calc
    _ = ‖A (∑ i, x i • (Pi.single i (1:𝕜) : I → 𝕜))‖ := by rw [q]
    _ ≤ _ := by
      rw [map_sum,mul_sum]
      refine le_trans (norm_sum_le _ _) (sum_le_sum ?_)
      intro i _
      rw [map_smul,norm_smul,mul_comm]
      exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)
theorem bound : test A b → axis A b := by
  intro h i
  simpa only [unit (𝕜 := 𝕜),mul_one] using h (Pi.single i 1)
omit [DecidableEq I] in
theorem scale (p : 0 ≤ b) : test A b → ball A b := by
  intro h x q
  exact (h x).trans (mul_le_of_le_one_right p q)
theorem inspect : ball A b → axis A b := fun h i => h _ (unit (𝕜 := 𝕜) i).le
theorem common [Nonempty I] :
    ∃ i : I, test A ‖A (Pi.single i 1)‖ ∧
      ∀ c : ℝ, test A c → ‖A (Pi.single i 1)‖ ≤ c := by
  obtain ⟨i,_,hi⟩ := univ.exists_max_image (fun j => ‖A (Pi.single j 1)‖) univ_nonempty
  exact ⟨i,radial A _ (fun j => hi j (mem_univ _)),fun c h => bound A c h i⟩
end
end ColumnBound
