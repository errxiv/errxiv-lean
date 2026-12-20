import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace RabeStaats.AttentionMerge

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
  -- Rescale the denominators to the common max.
  have h1 : ℓ₁ * Real.exp (m₁ - max m₁ m₂)
      = Finset.sum A (fun i => Real.exp (s i - max m₁ m₂)) := by
    rw [hℓ₁, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Real.exp_add]
    have h : s i - m₁ + (m₁ - max m₁ m₂) = s i - max m₁ m₂ := by ring
    rw [h]
  have h2 : ℓ₂ * Real.exp (m₂ - max m₁ m₂)
      = Finset.sum B (fun i => Real.exp (s i - max m₁ m₂)) := by
    rw [hℓ₂, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Real.exp_add]
    have h : s i - m₂ + (m₂ - max m₁ m₂) = s i - max m₁ m₂ := by ring
    rw [h]
  -- Rescale the numerators to the common max.
  have h3 : ℓ₁ * Real.exp (m₁ - max m₁ m₂) * O₁
      = Finset.sum A (fun i => v i * Real.exp (s i - max m₁ m₂)) := by
    calc ℓ₁ * Real.exp (m₁ - max m₁ m₂) * O₁
        = (ℓ₁ * O₁) * Real.exp (m₁ - max m₁ m₂) := by ring
      _ = Finset.sum A (fun i => v i * Real.exp (s i - m₁))
            * Real.exp (m₁ - max m₁ m₂) := by rw [hO₁']
      _ = Finset.sum A (fun i => v i * Real.exp (s i - max m₁ m₂)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [mul_assoc, ← Real.exp_add]
        have h : s i - m₁ + (m₁ - max m₁ m₂) = s i - max m₁ m₂ := by ring
        rw [h]
  have h4 : ℓ₂ * Real.exp (m₂ - max m₁ m₂) * O₂
      = Finset.sum B (fun i => v i * Real.exp (s i - max m₁ m₂)) := by
    calc ℓ₂ * Real.exp (m₂ - max m₁ m₂) * O₂
        = (ℓ₂ * O₂) * Real.exp (m₂ - max m₁ m₂) := by ring
      _ = Finset.sum B (fun i => v i * Real.exp (s i - m₂))
            * Real.exp (m₂ - max m₁ m₂) := by rw [hO₂']
      _ = Finset.sum B (fun i => v i * Real.exp (s i - max m₁ m₂)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [mul_assoc, ← Real.exp_add]
        have h : s i - m₂ + (m₂ - max m₁ m₂) = s i - max m₁ m₂ := by ring
        rw [h]
  -- Merge the disjoint blocks.
  rw [h3, h4, h1, h2, ← Finset.sum_union hAB, ← Finset.sum_union hAB]

end RabeStaats.AttentionMerge
