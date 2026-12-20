import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace ContextLearn

-- 论文 p.7 承接 p.6 Theorem 1：确定性 margin 不等式 △pred > △orig/2 + c1^2 − 1（c1 为似然比常数，0 ≤ c1 ≤ 1）。
-- 这里只做该不等式的代数误差推论：若 c1^2 ≥ 1 − ε，则 △pred > △orig/2 − ε；不重证概率 1 − δ 与样本量 m_D̃ 部分。
theorem margin_loss_at_most_epsilon (origMargin predMargin c1 ε : ℝ)
    (hc1nonneg : 0 ≤ c1) (hc1le : c1 ≤ 1)
    (hTheorem1 : origMargin / 2 + (c1 ^ 2 - 1) < predMargin)
    (hSqClose : 1 - ε ≤ c1 ^ 2) :
    origMargin / 2 - ε < predMargin := by
  linarith

end ContextLearn
