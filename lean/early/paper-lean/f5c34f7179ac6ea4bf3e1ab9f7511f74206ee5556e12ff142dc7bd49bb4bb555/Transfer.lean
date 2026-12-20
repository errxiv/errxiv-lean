import Draft

namespace RabeStaats
namespace AttentionMerge

open P004.OnlineSoftmax

/-- Two-block merge of the attention numerator (Rabe–Staats p.2 eq. (1), p.4 rescale-then-merge),
proved for one real value coordinate. `A`, `B` are disjoint finite index blocks; `m₁`, `m₂` are the
block reference scores and `N₁`, `N₂` the block numerators relative to those references.
Merging with reference `max m₁ m₂` gives exactly the numerator of the union block. -/
theorem two_block_weighted_numerator
    (s v : ℕ → ℝ) (A B : Finset ℕ) (hAB : Disjoint A B)
    (m₁ m₂ N₁ N₂ : ℝ)
    (hN₁ : N₁ = weightedExp A s v m₁)
    (hN₂ : N₂ = weightedExp B s v m₂) :
    N₁ * Real.exp (m₁ - max m₁ m₂) + N₂ * Real.exp (m₂ - max m₁ m₂)
      = weightedExp (A ∪ B) s v (max m₁ m₂) := by
  rw [hN₁, hN₂]
  exact weightedExp_merge A B hAB s v m₁ m₂ _

end AttentionMerge
end RabeStaats
