import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

-- 在线 softmax / FlashAttention 指数分块（Milakov & Gimelshein 2018; Dao et al. 2022）。
namespace P004
namespace OnlineSoftmax

lemma exp_rescale (a m m' : ℝ) :
    Real.exp (a - m) * Real.exp (m - m') = Real.exp (a - m') := by
  rw [← Real.exp_add]; ring_nf

noncomputable abbrev weightedExp (A : Finset ℕ) (s v : ℕ → ℝ) (m : ℝ) : ℝ :=
  Finset.sum A (fun i => v i * Real.exp (s i - m))

lemma weightedExp_merge (A B : Finset ℕ) (h : Disjoint A B) (s v : ℕ → ℝ) (m₁ m₂ m' : ℝ) :
    weightedExp A s v m₁ * Real.exp (m₁ - m') + weightedExp B s v m₂ * Real.exp (m₂ - m')
      = weightedExp (A ∪ B) s v m' := by
  simp only [weightedExp, Finset.sum_mul, mul_assoc, exp_rescale]
  rw [Finset.sum_union h]

theorem online_normalizer_rescale (x : ℕ → ℝ) (n : ℕ) (m d : ℝ)
    (hd : d = Finset.sum (Finset.range n) (fun j => Real.exp (x j - m))) :
    d * Real.exp (m - max m (x n)) + Real.exp (x n - max m (x n))
      = Finset.sum (Finset.range (n + 1)) (fun j => Real.exp (x j - max m (x n))) := by
  rw [hd, Finset.sum_mul, Finset.sum_range_succ]
  simp only [exp_rescale]

end OnlineSoftmax
end P004
