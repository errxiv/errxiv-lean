import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/- Source: PaLM compute report (P177), PDF p.7, Section 2.1, which uses the heuristic
   FLOPs ~ 6 * N * D to choose the token count under a compute budget.  Scope: algebraic
   consequences of that proxy in exact rational arithmetic -- joint k-fold scaling of N
   and D multiplies cost by k^2, and at a fixed positive budget a larger model affords
   strictly fewer tokens.  No optimality of any scaling exponent is claimed. -/

namespace PalmCompute

/-- Heuristic compute proxy C = 6 * N * D. -/
def proxyFLOPs (N D : ℚ) : ℚ :=
  6 * N * D

/-- Tokens affordable for model size N under budget C, solving the proxy for D. -/
def tokensFor (C N : ℚ) : ℚ :=
  C / (6 * N)

/-- Scaling N and D both by k scales the proxy cost by k^2; and at a fixed positive
    budget, increasing the model size strictly decreases the affordable token count. -/
theorem proxy_scaling_and_fixed_budget_tradeoff :
    (∀ N D k : ℚ, proxyFLOPs (k * N) (k * D) = k ^ 2 * proxyFLOPs N D)
      ∧ (∀ C N₁ N₂ : ℚ, 0 < C → 0 < N₁ → N₁ < N₂ → tokensFor C N₂ < tokensFor C N₁) := by
  refine ⟨?_, ?_⟩
  · intro N D k
    simp only [proxyFLOPs]
    ring
  · intro C N₁ N₂ hC h₁ h₂
    have e₁ : (0 : ℚ) < 6 * N₁ := by linarith
    have e₃ : 6 * N₁ < 6 * N₂ := by linarith
    simp only [tokensFor]
    exact div_lt_div_of_pos_left hC e₁ e₃

end PalmCompute
