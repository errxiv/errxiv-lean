namespace UncertainTree

-- P497 第 3 页 Table 1：Game of 24（LLaMA-2-70B，测试索引 901–1000）成功率，按千分比记为 Nat（37% = 370）。
-- ToT b=1 为 370、TouT b=1 为 420；ToT b=5 为 560、TouT b=5 为 650；CoT-SC 为 72。
def totBreadthOne : Nat := 370
def toutBreadthOne : Nat := 420
def totBreadthFive : Nat := 560
def toutBreadthFive : Nat := 650
def cotSelfConsistency : Nat := 72

-- 同一宽度限制 b 下 TouT 均优于 ToT（差 5.0 与 9.0 个百分点），且两者都远高于非树式 CoT-SC。
theorem toutImprovesOverTotAtBothBreadthLimits :
    toutBreadthOne - totBreadthOne = 50 ∧
    toutBreadthFive - totBreadthFive = 90 ∧
    toutBreadthOne > cotSelfConsistency ∧
    toutBreadthFive > toutBreadthOne := by
  decide

end UncertainTree
