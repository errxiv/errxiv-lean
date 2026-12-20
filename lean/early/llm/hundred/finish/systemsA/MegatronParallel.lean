import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace MegatronParallel

-- Megatron-LM 论文印刷页 4 的式 (2)：A 按行分块、X 按列分块时 XA = X1*A1 + X2*A2，GeLU 之前必须先合并分块结果。
-- 只声称一个实数输出坐标的小实例：输入四坐标分两块，各块先做二项内积，两块合并等于四项顺次累加。

theorem rowParallelTwoBlockSingleOutputCoordinate
    (x₁ x₂ x₃ x₄ a₁ a₂ a₃ a₄ : ℝ) :
    (x₁ * a₁ + x₂ * a₂) + (x₃ * a₃ + x₄ * a₄) =
      x₁ * a₁ + x₂ * a₂ + x₃ * a₃ + x₄ * a₄ := by
  ring

end MegatronParallel
