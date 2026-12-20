import Mathlib.Tactic.Ring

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
  simp only [alwaysIterativeCalls, adaptiveRetrievalCalls, savedRetrievalCalls]
  ring

end AdaptiveRag
