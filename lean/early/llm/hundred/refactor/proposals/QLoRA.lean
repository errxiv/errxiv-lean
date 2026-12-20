import Adapters

-- QLoRA (Dettmers et al. 2023): 量化底座反量化后与 LoRA 增量的合并/折叠。
namespace QLoRA

variable {E F G H : Type*}
  [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G] [AddCommGroup H] [Module ℝ H]

theorem merge_dequant {S : Type*} (dq : S → (F →ₗ[ℝ] G)) (s : S)
    (B : H →ₗ[ℝ] G) (A : F →ₗ[ℝ] H) (x : F) :
    (dq s + B.comp A) x = dq s x + B (A x) :=
  Adapters.merge (dq s) B A x

theorem fold_dequant {S : Type*} (dq : S → (F →ₗ[ℝ] G)) (s : S)
    (B : H →ₗ[ℝ] G) (A : F →ₗ[ℝ] H) (P : E →ₗ[ℝ] F) :
    (dq s + B.comp A).comp P = (dq s).comp P + B.comp (A.comp P) :=
  Adapters.fold (dq s) B A P

end QLoRA
