import Mathlib.Data.Real.Basic

namespace SimPO

/-- 式 (3)(4)(6)（论文公式）：w、l 为长度归一奖励（长度非空），γ 为原文 margin。
代数推论（非 SimPO 原算法步骤）：两奖励各加同一提示基准 c 后归一分差 logit 不变。 -/
theorem logit_common_baseline (β γ c Sw Sl : ℝ) (lw ll : ℕ) (hw : lw ≠ 0) (hl : ll ≠ 0) :
    let w := β * Sw / (lw : ℝ)
    let l := β * Sl / (ll : ℝ)
    (w + c) - (l + c) - γ = w - l - γ := by
  simp only [add_sub_add_right_eq_sub]

end SimPO
