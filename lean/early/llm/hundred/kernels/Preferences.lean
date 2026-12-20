import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

/-! DPO (P014 p.4)：式 (5) 把奖励写成“策略项 + 只依赖提示 x 的共同基准 β·log Z(x)”，
Bradley–Terry 只用两个得分之差，故基准消去（式 (6) 的关键一步）。
以下均为该重参数化假设下的实数恒等式，不含偏好模型拟合或训练效果的断言。 -/

/-- 同一提示下的共同基准在相减时消去。 -/
theorem dpo_common_baseline (s₁ s₂ c : ℝ) :
    (s₁ + c) - (s₂ + c) = s₁ - s₂ := by
  ring

/-- 取 c = β·log Z(x)：式 (5) 的两奖励之差等于 β·(s₁ − s₂)，配分函数不出现。 -/
theorem dpo_partition_cancels (β logZ s₁ s₂ : ℝ) :
    (β * s₁ + β * logZ) - (β * s₂ + β * logZ) = β * (s₁ - s₂) := by
  ring

/-- logistic 函数 σ(t) = 1 / (1 + exp(−t))。 -/
noncomputable def sigmoid (t : ℝ) : ℝ := 1 / (1 + Real.exp (-t))

/-- 式 (6)：同一提示下两个 sigmoid 输入相等，故偏好概率与 log Z(x) 无关。 -/
theorem dpo_sigmoid_same_prompt (β logZ s₁ s₂ : ℝ) :
    sigmoid ((β * s₁ + β * logZ) - (β * s₂ + β * logZ)) = sigmoid (β * (s₁ - s₂)) := by
  rw [dpo_partition_cancels]
