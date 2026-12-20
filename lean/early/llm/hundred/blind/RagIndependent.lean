import Mathlib.Analysis.SpecialFunctions.Exp

namespace P004
namespace RagToken

theorem rag_token_merge (A B : Finset ℕ) (h : Disjoint A B) (s g : ℕ → ℝ)
    (m₁ m₂ Z : ℝ) :
    (∑ z ∈ A, g z * Real.exp (s z - m₁)) * Real.exp m₁ / Z
      + (∑ z ∈ B, g z * Real.exp (s z - m₂)) * Real.exp m₂ / Z
    = (∑ z ∈ A ∪ B, g z * Real.exp (s z)) / Z := by
  have key : ∀ (S : Finset ℕ) (m : ℝ),
      (∑ z ∈ S, g z * Real.exp (s z - m)) * Real.exp m = ∑ z ∈ S, g z * Real.exp (s z) := by
    intro S m
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro z _
    simp only [Real.exp_sub, mul_assoc, div_mul_cancel₀ _ (Real.exp_ne_zero m)]
  rw [← add_div, key A m₁, key B m₂, Finset.sum_union h]
