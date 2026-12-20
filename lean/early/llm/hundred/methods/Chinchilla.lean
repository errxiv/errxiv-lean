import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Chinchilla (P013), PDF p.7, Section 3.3 "Efficient frontier": the compute constraint
`FLOPs(N, D) ≈ 6 N D` attributed there to Kaplan et al. (2020).

Boundary: only that algebraic constraint, over the exact reals.  Multiplying the parameter
count by `k` and dividing the token count by the same `k` leaves the proxy FLOP count exactly
fixed; algebraically `k ≠ 0` suffices, while the paper's scaling interpretation is `k > 0`
(larger model, proportionally fewer tokens).  The fitted loss `L̂`, the constant `G`,
Equation (4) and the empirical exponents `a = 0.46`, `b = 0.54` are measurements, not
theorems, and are not formalized.
-/

namespace ChinchillaP013

/-- The proxy training compute of Section 3.3, in FLOPs. -/
noncomputable def proxyFLOPs (N D : ℝ) : ℝ := 6 * N * D

/-- p.7: parameters times `k`, tokens divided by `k`, same compute budget. -/
theorem isoFLOP_trade (N D k : ℝ) (hk : k ≠ 0) :
    proxyFLOPs (k * N) (D / k) = proxyFLOPs N D := by
  unfold proxyFLOPs
  field_simp [hk]
  ring

end ChinchillaP013
