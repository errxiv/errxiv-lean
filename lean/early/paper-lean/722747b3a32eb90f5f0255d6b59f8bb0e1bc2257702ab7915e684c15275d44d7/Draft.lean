import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

namespace P004
namespace OnlineSoftmax

/-- Core exact-real rescaling identity used in the inductive step of Theorem 1 (p. 3):
a summand normalized by the old maximum `m`, multiplied by `exp (m - m')`, is exactly the
same summand normalized by the new maximum `m'`. No order hypothesis is needed. -/
lemma exp_rescale (a m m' : ℝ) :
    Real.exp (a - m) * Real.exp (m - m') = Real.exp (a - m') := by
  have h : (a - m) + (m - m') = a - m' := by ring
  rw [← Real.exp_add, h]

/-- The weighted exponential reduction shared by the papers: finite block `A`, scores `s`,
one value coordinate `v`, reference score `m`. A value coordinate gives the attention numerator;
the value `1` gives the denominator (after `one_mul`). Transparent, so the `Finset.sum` spellings
in the statements below are the same term up to unfolding. -/
noncomputable abbrev weightedExp (A : Finset ℕ) (s v : ℕ → ℝ) (m : ℝ) : ℝ :=
  Finset.sum A (fun i => v i * Real.exp (s i - m))

/-- Rescale-then-merge, the general block law: two disjoint blocks kept at their own reference
scores `m₁`, `m₂` are re-referenced to a common `m'` and added. The Rabe–Staats numerator merge
and both halves (numerator, and value `1` normalizer) of the FlashAttention row merge are
instances of this single computation. -/
lemma weightedExp_merge (A B : Finset ℕ) (h : Disjoint A B) (s v : ℕ → ℝ) (m₁ m₂ m' : ℝ) :
    weightedExp A s v m₁ * Real.exp (m₁ - m') + weightedExp B s v m₂ * Real.exp (m₂ - m')
      = weightedExp (A ∪ B) s v m' := by
  simp only [weightedExp, Finset.sum_mul, mul_assoc, exp_rescale]
  rw [Finset.sum_union h]

/-- One step of Algorithm 3, line 5 (p. 3), over the exact reals: if `d` is the normalizer
of the first `n` entries relative to `m`, then rescaling `d` to `max m (x n)` and adding the
new term gives the normalizer of the first `n+1` entries relative to `max m (x n)`. -/
theorem online_normalizer_rescale (x : ℕ → ℝ) (n : ℕ) (m d : ℝ)
    (hd : d = Finset.sum (Finset.range n) (fun j => Real.exp (x j - m))) :
    d * Real.exp (m - max m (x n)) + Real.exp (x n - max m (x n))
      = Finset.sum (Finset.range (n + 1)) (fun j => Real.exp (x j - max m (x n))) := by
  rw [hd, Finset.sum_mul, Finset.sum_range_succ]
  simp only [exp_rescale]

end OnlineSoftmax
end P004
