import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Transfer

namespace RabeStaats
namespace AttentionMerge

open P004.OnlineSoftmax

/-- FlashAttention (Dao–Fu–Ermon–Rudra–Ré), p.4–5, Algorithm 1 lines 11–12, for **one row and one
value coordinate**.

`A` is the set of key indices already consumed, `B` the current key block (`Disjoint A B`).
`s i` is the score of key `i` in the fixed row, `v i` its value in the fixed coordinate.
`m₁, m₂` are the two reference scores (in the algorithm: the running `mᵢ` and the block `m̃ᵢⱼ`),
`ℓ₁, ℓ₂` the block normalizers relative to those references, and `O₁, O₂` the **already normalized**
block outputs, i.e. `O = (∑ v·exp(s−m)) / ℓ`.

Under the explicit nonvanishing conditions `ℓ₁ ≠ 0`, `ℓ₂ ≠ 0`, rescaling the two normalized outputs
by `ℓ·exp(m − max m₁ m₂)` and dividing by the merged normalizer `ℓ_new` (line 11) reproduces exactly
the softmax-weighted value coordinate of the union block (line 12, and the correctness statement of
Theorem 1 restricted to one coordinate).

This is one step beyond `two_block_weighted_numerator`: that lemma merges *unnormalized* numerators;
here we first un-normalize (`ℓ * O`), merge, and then re-normalize by `ℓ_new`. Both merges are the
same `P004.OnlineSoftmax.weightedExp_merge`, called with `v` and with the value `1`. -/
theorem merged_row_coordinate
    (s v : ℕ → ℝ) (A B : Finset ℕ) (hAB : Disjoint A B)
    (m₁ m₂ ℓ₁ ℓ₂ O₁ O₂ : ℝ)
    (hℓ₁ : ℓ₁ = Finset.sum A (fun i => Real.exp (s i - m₁)))
    (hℓ₂ : ℓ₂ = Finset.sum B (fun i => Real.exp (s i - m₂)))
    (hO₁ : O₁ = weightedExp A s v m₁ / ℓ₁)
    (hO₂ : O₂ = weightedExp B s v m₂ / ℓ₂)
    (hℓ₁ne : ℓ₁ ≠ 0) (hℓ₂ne : ℓ₂ ≠ 0) :
    (ℓ₁ * Real.exp (m₁ - max m₁ m₂) * O₁ + ℓ₂ * Real.exp (m₂ - max m₁ m₂) * O₂)
        / (ℓ₁ * Real.exp (m₁ - max m₁ m₂) + ℓ₂ * Real.exp (m₂ - max m₁ m₂))
      = weightedExp (A ∪ B) s v (max m₁ m₂)
          / Finset.sum (A ∪ B) (fun i => Real.exp (s i - max m₁ m₂)) := by
  -- Un-normalize (`O * ℓ`) and merge the numerators; merge again at value `1` for the normalizer.
  have hnum := two_block_weighted_numerator s v A B hAB m₁ m₂ (O₁ * ℓ₁) (O₂ * ℓ₂)
    ((eq_div_iff hℓ₁ne).mp hO₁) ((eq_div_iff hℓ₂ne).mp hO₂)
  have hden := two_block_weighted_numerator s (fun _ => (1 : ℝ)) A B hAB m₁ m₂ ℓ₁ ℓ₂
    (by simpa only [weightedExp, one_mul] using hℓ₁)
    (by simpa only [weightedExp, one_mul] using hℓ₂)
  simp only [weightedExp, one_mul] at hden
  -- Both sides are now the same quotient; `ring` fixes the factor order.
  rw [hden, ← hnum]
  ring

end AttentionMerge
end RabeStaats
