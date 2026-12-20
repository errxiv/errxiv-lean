import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.LinearMap.Basic

namespace QALoRA

variable {X H R Y : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup H] [Module ℝ H]
  [AddCommGroup R] [Module ℝ R] [AddCommGroup Y] [Module ℝ Y]

/-- Algorithm 1 前向（论文公式）：只在支路做 group pooling P，冻结权重 W 仍作用于原始 x；
具体分组与量化零点不在本结论内。 -/
theorem qalora_forward (W : X →ₗ[ℝ] Y) (B : R →ₗ[ℝ] Y) (A : H →ₗ[ℝ] R) (P : X →ₗ[ℝ] H) (x : X) :
    (W + B.comp (A.comp P)) x = W x + B (A (P x)) :=
  rfl

end QALoRA
