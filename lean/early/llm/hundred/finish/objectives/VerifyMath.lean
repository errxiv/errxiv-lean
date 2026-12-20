import Mathlib.Analysis.SpecialFunctions.Exp

namespace VerifyMath

-- 论文 p.7 §4.2：verifier 对每个候选解输出“正确概率”分，测试时按分搜索取最高者。
-- 离散打分模型：分值用 Int 千分比刻度（0–1000 对应概率 0–1）；以已有最优分 best 为初值，加入新候选后取 max，
-- 故最优分单调不减（负分不会被空表约定人为抬成 0）；此结论与正确率无关。
def bestAfterNewCandidate (best newScore : Int) : Int :=
  max best newScore

theorem adding_candidate_does_not_lower_best_score (best newScore : Int) :
    best ≤ bestAfterNewCandidate best newScore := by
  unfold bestAfterNewCandidate
  exact le_max_left best newScore

end VerifyMath
