import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Source: DoReMi (P342), PDF p.4, Algorithm 1, line
   "alpha_t <- (1 - c) * alpha'_t[i] / sum_j alpha'_t[j] + c * u" with u = (1/k) * 1 and
   c in [0,1].  Scope: that renormalise-and-smooth line, with w already the normalised
   reweighted domain weights (sum w = 1), so the update is (1 - c) * w i + c * u i.
   With u constant 1/k and sum u = 1, the smoothed weights sum to 1 and every domain
   keeps at least c * u i, which is the uniform floor c/k. -/

namespace DomainMix

/-- The smoothing update of Algorithm 1 on normalised domain weights. -/
def smooth {k : Type*} [Fintype k] (c : ℝ) (w u : k → ℝ) (i : k) : ℝ :=
  (1 - c) * w i + c * u i

/-- Smoothing preserves normalisation and leaves every domain at least c * u i = c/k. -/
theorem smooth_normalised_with_floor (k : Type*) [Fintype k]
    (c : ℝ) (hc : 0 ≤ c) (hc1 : c ≤ 1) (w u : k → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hwsum : ∑ i : k, w i = 1) (husum : ∑ i : k, u i = 1) :
    (∑ i : k, smooth c w u i = 1)
      ∧ (∀ i : k, c * u i ≤ smooth c w u i) := by
  refine ⟨?_, ?_⟩
  · simp only [smooth, Finset.sum_add_distrib, ← Finset.mul_sum, hwsum, husum]
    ring
  · intro i
    have h1 : (0 : ℝ) ≤ 1 - c := by linarith
    have h2 : (0 : ℝ) ≤ (1 - c) * w i := mul_nonneg h1 (hw i)
    simp only [smooth]
    linarith

end DomainMix
