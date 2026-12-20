import ComputeLaw
import Mathlib.Data.Rat.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

-- PaLM (Chowdhery et al. 2022): compute scaling and fixed-budget tokens.
namespace PalmCompute

def proxyFLOPs (N D : ℚ) : ℚ := ComputeLaw.proxy N D

def tokensFor (C N : ℚ) : ℚ := C / (6 * N)

theorem proxy_scaling_and_fixed_budget_tradeoff :
    (∀ N D k : ℚ, proxyFLOPs (k * N) (k * D) = k ^ 2 * proxyFLOPs N D)
      ∧ (∀ C N₁ N₂ : ℚ, 0 < C → 0 < N₁ → N₁ < N₂ → tokensFor C N₂ < tokensFor C N₁) := by
  refine ⟨?_, ?_⟩
  · intro N D k
    simp only [proxyFLOPs, ComputeLaw.proxy]
    ring
  · intro C N₁ N₂ hC h₁ h₂
    have e₁ : (0 : ℚ) < 6 * N₁ := by linarith
    have e₃ : 6 * N₁ < 6 * N₂ := by linarith
    simp only [tokensFor]
    exact div_lt_div_of_pos_left hC e₁ e₃

end PalmCompute
