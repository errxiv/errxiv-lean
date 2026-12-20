import Mathlib.Data.Nat.Choose.Basic

namespace DistilledRank

-- 指令蒸馏论文印刷页 5 的表 1 给出的是复杂度阶：pointwise O(n)、pairwise O(n^2)，n 为待排候选数。
-- 此处只计理想全枚举无序对的模型调用数 C(n,2)（不含正反次序等具体实现带来的额外调用）：n=8 时为 28 次，而 pointwise 为 8 次。

def idealPairwiseComparisons (n : Nat) : Nat := Nat.choose n 2

def pointwiseScoringCalls (n : Nat) : Nat := n

theorem eightCandidateIdealCallCounts :
    idealPairwiseComparisons 8 = 28 ∧ pointwiseScoringCalls 8 = 8 := by
  decide

end DistilledRank
