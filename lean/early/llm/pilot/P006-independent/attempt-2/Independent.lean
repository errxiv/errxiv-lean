import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

namespace RabeStaats.AttentionMerge

/-- Rescaling a weighted block sum by `exp (m - M)` shifts the score reference
from `m` to `M`. -/
lemma rescale_sum_mul_exp {ι : Type*} (s f : ι → ℝ) (C : Finset ι) (m M : ℝ) :
    (Finset.sum C (fun i => f i * Real.exp (s i - m))) * Real.exp (m - M)
      = Finset.sum C (fun i => f i * Real.exp (s i - M)) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [mul_assoc, ← Real.exp_add]
  have h : s i - m + (m - M) = s i - M := by ring
  rw [h]

theorem merged_row_coordinate
    (s v : ℕ → ℝ) (A B : Finset ℕ) (hAB : Disjoint A B)
    (m₁ m₂ ℓ₁ ℓ₂ O₁ O₂ : ℝ)
    (hℓ₁ : ℓ₁ = Finset.sum A (fun i => Real.exp (s i - m₁)))
    (hℓ₂ : ℓ₂ = Finset.sum B (fun i => Real.exp (s i - m₂)))
    (hO₁ : O₁ = Finset.sum A (fun i => v i * Real.exp (s i - m₁)) / ℓ₁)
    (hO₂ : O₂ = Finset.sum B (fun i => v i * Real.exp (s i - m₂)) / ℓ₂)
    (hℓ₁ne : ℓ₁ ≠ 0) (hℓ₂ne : ℓ₂ ≠ 0) :
    (ℓ₁ * Real.exp (m₁ - max m₁ m₂) * O₁ + ℓ₂ * Real.exp (m₂ - max m₁ m₂) * O₂)
        / (ℓ₁ * Real.exp (m₁ - max m₁ m₂) + ℓ₂ * Real.exp (m₂ - max m₁ m₂))
      = Finset.sum (A ∪ B) (fun i => v i * Real.exp (s i - max m₁ m₂))
          / Finset.sum (A ∪ B) (fun i => Real.exp (s i - max m₁ m₂)) := by
  -- Cancel the normalizers against the unnormalized weighted sums.
  have hO₁' : ℓ₁ * O₁ = Finset.sum A (fun i => v i * Real.exp (s i - m₁)) := by
    rw [hO₁, mul_comm, div_mul_cancel₀ _ hℓ₁ne]
  have hO₂' : ℓ₂ * O₂ = Finset.sum B (fun i => v i * Real.exp (s i - m₂)) := by
    rw [hO₂, mul_comm, div_mul_cancel₀ _ hℓ₂ne]
  -- Denominators: rescale with constant weight `1`.
  have h1 : ℓ₁ * Real.exp (m₁ - max m₁ m₂)
      = Finset.sum A (fun i => Real.exp (s i - max m₁ m₂)) := by
    rw [hℓ₁]
    simpa only [one_mul] using rescale_sum_mul_exp s (fun _ => 1) A m₁ (max m₁ m₂)
  have h2 : ℓ₂ * Real.exp (m₂ - max m₁ m₂)
      = Finset.sum B (fun i => Real.exp (s i - max m₁ m₂)) := by
    rw [hℓ₂]
    simpa only [one_mul] using rescale_sum_mul_exp s (fun _ => 1) B m₂ (max m₁ m₂)
  -- Numerators: rescale with weight `v`.
  have h3 : ℓ₁ * Real.exp (m₁ - max m₁ m₂) * O₁
      = Finset.sum A (fun i => v i * Real.exp (s i - max m₁ m₂)) := by
    rw [mul_right_comm, hO₁']
    exact rescale_sum_mul_exp s v A m₁ (max m₁ m₂)
  have h4 : ℓ₂ * Real.exp (m₂ - max m₁ m₂) * O₂
      = Finset.sum B (fun i => v i * Real.exp (s i - max m₁ m₂)) := by
    rw [mul_right_comm, hO₂']
    exact rescale_sum_mul_exp s v B m₂ (max m₁ m₂)
  -- Merge the disjoint blocks.
  rw [h3, h4, h1, h2, ← Finset.sum_union hAB, ← Finset.sum_union hAB]

end RabeStaats.AttentionMerge
