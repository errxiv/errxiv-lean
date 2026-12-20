import Draft
import Mathlib.Data.Real.Basic

/-!
FlashAttention-2 (P007), PDF p.6: the two-block display for `ℓ^(2)`, `Õ^(2)` and
`O^(2) = diag(ℓ^(2))⁻¹ Õ^(2)`, i.e. normalization delayed to line 12 of Algorithm 1.

Boundary: one attention row and ONE value coordinate, over the exact reals.  The numerator
(values `v`) and the denominator (constant value `1`) are the same unnormalized computation,
both kept at the block references `m₁`, `m₂`, both re-referenced to the common maximum `m'`
by `P004.OnlineSoftmax.weightedExp_merge`, and divided only afterwards.  No claim about
tiled matrix products, HBM traffic or floating point.
-/

namespace FlashTwoP007

open P004.OnlineSoftmax

/-- p.6, two blocks: re-referencing the unnormalized numerator and the unnormalized
denominator to the common maximum `m'` and then dividing gives the merged row's output.
The single ratio equation reuses `weightedExp_merge` twice, once with values `v` and once
with the constant value `1`. -/
theorem flash2_two_block_output (A B : Finset ℕ) (hdis : Disjoint A B)
    (s v : ℕ → ℝ) (m₁ m₂ m' : ℝ) :
    (weightedExp A s v m₁ * Real.exp (m₁ - m') + weightedExp B s v m₂ * Real.exp (m₂ - m'))
      / (weightedExp A s (fun _ => 1) m₁ * Real.exp (m₁ - m')
          + weightedExp B s (fun _ => 1) m₂ * Real.exp (m₂ - m'))
      = weightedExp (A ∪ B) s v m' / weightedExp (A ∪ B) s (fun _ => 1) m' := by
  rw [weightedExp_merge A B hdis s v m₁ m₂ m',
    weightedExp_merge A B hdis s (fun _ => 1) m₁ m₂ m']

end FlashTwoP007
