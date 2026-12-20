import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperTables

-- ComputeLaw.lean
/- Shared training-compute proxy C ≈ 6ND (PaLM; Chinchilla).
Only `OfNat R 6` and `Mul R` are required, so unfolding `proxy` at ℝ or ℚ yields
literally the original `6 * N * D` with that type's own numeral instance. -/
namespace ComputeLaw

def proxy {R : Type*} [OfNat R 6] [Mul R] (N D : R) : R := 6 * N * D

end ComputeLaw

-- AdaptiveRag.lean
namespace AdaptiveRag

-- 论文 p.4 §3.1–3.2：三类复杂度分别走 non-retrieval / single-step / multi-step（迭代）策略。
-- 计数抽象（单位：检索调用次数）：easy/single/multi 为三类题数；迭代步数记为 t+2（即 K ≥ 2 的固定步数简化，非原文硬参数）。
-- 结论：每题都跑 t+2 步的总调用 = 自适应路由调用 (single+(t+2)*multi) + 节省量 ((t+2)*easy+(t+1)*single)，Nat 无减法；不含性能声称。
def adaptiveRetrievalCalls (easy single multi t : Nat) : Nat :=
  single + (t + 2) * multi

def alwaysIterativeCalls (easy single multi t : Nat) : Nat :=
  (easy + single + multi) * (t + 2)

def savedRetrievalCalls (easy single t : Nat) : Nat :=
  (t + 2) * easy + (t + 1) * single

theorem adaptive_routing_call_accounting (easy single multi t : Nat) :
    alwaysIterativeCalls easy single multi t
      = adaptiveRetrievalCalls easy single multi t + savedRetrievalCalls easy single t := by
  simp [adaptiveRetrievalCalls, alwaysIterativeCalls, savedRetrievalCalls] <;> ring

end AdaptiveRag

-- CascadeDecision.lean
namespace CascadeDecision

-- 论文 p.3 §2.2：decision maker 只在弱模型答案一致性不足时才升级调用强模型；式 (2) 的 s 为一致率。
-- 抽象：requests 为请求数，escalated 为被升级数，cost 单位为“每请求每模型的抽象调用价”；总成本 = 弱模型全调 + 强模型仅升级部分。

variable (requests escalated weakCost strongCost : Nat)

def cascadeCost  : Nat :=
  requests * weakCost + escalated * strongCost

theorem cascade_extra_calls_and_cost
     (hEsc : escalated ≤ requests) :
    cascadeCost requests escalated weakCost strongCost
      = requests * (weakCost + strongCost) - (requests - escalated) * strongCost := by
  have hsplit : (requests - escalated) * strongCost + escalated * strongCost
      = requests * strongCost := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hEsc]
  simp only [cascadeCost, Nat.mul_add]
  omega



end CascadeDecision

-- DistilledRank.lean
namespace DistilledRank

-- 指令蒸馏论文印刷页 5 的表 1 给出的是复杂度阶：pointwise O(n)、pairwise O(n^2)，n 为待排候选数。
-- 此处只计理想全枚举无序对的模型调用数 C(n,2)（不含正反次序等具体实现带来的额外调用）：n=8 时为 28 次，而 pointwise 为 8 次。

def idealPairwiseComparisons (n : Nat) : Nat := Nat.choose n 2

def pointwiseScoringCalls (n : Nat) : Nat := n

table_fact eightCandidateIdealCallCounts :
    idealPairwiseComparisons 8 = 28 ∧ pointwiseScoringCalls 8 = 8

end DistilledRank

-- PalmCompute.lean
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
    simp only [tokensFor]
    exact div_lt_div_of_pos_left hC (by linarith) (by linarith)

end PalmCompute

-- Chinchilla.lean
-- Chinchilla (Hoffmann et al. 2022): iso-FLOP allocation.
namespace ChinchillaP013

noncomputable def proxyFLOPs (N D : ℝ) : ℝ := ComputeLaw.proxy N D

theorem isoFLOP_trade (N D k : ℝ) (hk : k ≠ 0) :
    proxyFLOPs (k * N) (D / k) = proxyFLOPs N D := by
  unfold proxyFLOPs ComputeLaw.proxy
  field_simp [hk]
  ring

end ChinchillaP013
