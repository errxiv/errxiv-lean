import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.LinearMap.Basic

/-! LoRA (P008 p.4)：式 (3) 的权重层合并，以及线性预处理的折入（结合律）。
仅代数恒等式；不涉及秩、初始化与推理延迟等经验内容。 -/

namespace Adapters

variable {E F G H : Type*}
  [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G] [AddCommGroup H] [Module ℝ H]

/-- 式 (3) 与合并权重 W = W₀ + BA 逐点一致。 -/
theorem merge (W₀ : F →ₗ[ℝ] G) (B : H →ₗ[ℝ] G) (A : F →ₗ[ℝ] H) (x : F) :
    (W₀ + B.comp A) x = W₀ x + B (A x) := by
  rw [LinearMap.add_apply, LinearMap.comp_apply]

/-- 预处理 P 折入输入因子：(W₀ + BA) ∘ P = W₀ ∘ P + B ∘ (A ∘ P)。 -/
theorem fold (W₀ : F →ₗ[ℝ] G) (B : H →ₗ[ℝ] G) (A : F →ₗ[ℝ] H) (P : E →ₗ[ℝ] F) :
    (W₀ + B.comp A).comp P = W₀.comp P + B.comp (A.comp P) := by
  rw [LinearMap.add_comp, LinearMap.comp_assoc]

end Adapters
