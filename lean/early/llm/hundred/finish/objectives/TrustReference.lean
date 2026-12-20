import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace TrustReference

-- 论文 p.5 式 (8)：π_ref ← sg(α π_θ + (1 − α) π_ref^prev)，α ∈ [0,1]，每个优化步执行一次（图 3 中）。
-- 这里是单个参数坐标上的实数恒等式（不是分布混合）：新参考与旧参考坐标之差 = α × (当前策略坐标 − 旧参考坐标)。
theorem soft_update_coordinate_shift (α currentParam oldRefParam : ℝ) :
    (α * currentParam + (1 - α) * oldRefParam) - oldRefParam
      = α * (currentParam - oldRefParam) := by
  ring

end TrustReference
