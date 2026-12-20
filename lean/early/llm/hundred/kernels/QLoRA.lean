import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Adapters

/-! QLoRA (P009 p.5)：式 (6) 的解量化结果在训练期固定，建模为 ℝ 上的固定线性映射；
式 (5) 的合并直接实例化 Adapters 的引理。不声称 BF16/NF4 浮点逐位等价。 -/

namespace QLoRA

variable {E F G H : Type*}
  [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G] [AddCommGroup H] [Module ℝ H]

/-- `S` 为存储态（量化权重与量化常数），`dq` 为 doubleDequant 的实数建模。 -/
theorem merge_dequant {S : Type*} (dq : S → (F →ₗ[ℝ] G)) (s : S)
    (B : H →ₗ[ℝ] G) (A : F →ₗ[ℝ] H) (x : F) :
    (dq s + B.comp A) x = dq s x + B (A x) :=
  Adapters.merge (dq s) B A x

/-- 同一折入引理对解量化基座成立。 -/
theorem fold_dequant {S : Type*} (dq : S → (F →ₗ[ℝ] G)) (s : S)
    (B : H →ₗ[ℝ] G) (A : F →ₗ[ℝ] H) (P : E →ₗ[ℝ] F) :
    (dq s + B.comp A).comp P = (dq s).comp P + B.comp (A.comp P) :=
  Adapters.fold (dq s) B A P

end QLoRA
