import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Real.Basic

-- Adapters.lean
/-! LoRA (P008 p.4)：式 (3) 的权重层合并，以及线性预处理的折入（结合律）。
仅代数恒等式；不涉及秩、初始化与推理延迟等经验内容。 -/

namespace Adapters

variable {E F G H : Type*}
  [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G] [AddCommGroup H] [Module ℝ H]


variable (W₀ : F →ₗ[ℝ] G) (B : H →ₗ[ℝ] G) (A : F →ₗ[ℝ] H)
/-- 式 (3) 与合并权重 W = W₀ + BA 逐点一致。 -/
theorem merge  (x : F) :
    (W₀ + B.comp A) x = W₀ x + B (A x) := rfl

/-- 预处理 P 折入输入因子：(W₀ + BA) ∘ P = W₀ ∘ P + B ∘ (A ∘ P)。 -/
theorem fold  (P : E →ₗ[ℝ] F) :
    (W₀ + B.comp A).comp P = W₀.comp P + B.comp (A.comp P) := rfl



end Adapters

-- QLoRA.lean
-- QLoRA (Dettmers et al. 2023): 量化底座反量化后与 LoRA 增量的合并/折叠。
namespace QLoRA

variable {E F G H : Type*}
  [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G] [AddCommGroup H] [Module ℝ H]

variable {S : Type*} (dq : S → (F →ₗ[ℝ] G)) (s : S) (B : H →ₗ[ℝ] G) (A : F →ₗ[ℝ] H)


theorem merge_dequant  (x : F) :
    (dq s + B.comp A) x = dq s x + B (A x) :=
  Adapters.merge (dq s) B A x

theorem fold_dequant  (P : E →ₗ[ℝ] F) :
    (dq s + B.comp A).comp P = (dq s).comp P + B.comp (A.comp P) :=
  Adapters.fold (dq s) B A P



end QLoRA

-- QAShared.lean
namespace QALoRA

variable {X H R Y : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup H] [Module ℝ H]
  [AddCommGroup R] [Module ℝ R] [AddCommGroup Y] [Module ℝ Y]

/-- Algorithm 1 前向（论文公式）：只在支路做 group pooling P，冻结权重 W 仍作用于原始 x；
具体分组与量化零点不在本结论内。 -/
theorem qalora_forward (W : X →ₗ[ℝ] Y) (B : R →ₗ[ℝ] Y) (A : H →ₗ[ℝ] R) (P : X →ₗ[ℝ] H) (x : X) :
    (W + B.comp (A.comp P)) x = W x + B (A (P x)) :=
  Adapters.merge W B (A.comp P) x

end QALoRA
