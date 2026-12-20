import Mathlib.Algebra.Module.LinearMap.Basic

-- LoRA (Hu et al. 2021): 低秩增量的合并与折叠。
namespace Adapters

variable {E F G H : Type*}
  [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G] [AddCommGroup H] [Module ℝ H]

theorem merge (W₀ : F →ₗ[ℝ] G) (B : H →ₗ[ℝ] G) (A : F →ₗ[ℝ] H) (x : F) :
    (W₀ + B.comp A) x = W₀ x + B (A x) := by
  rw [LinearMap.add_apply, LinearMap.comp_apply]

theorem fold (W₀ : F →ₗ[ℝ] G) (B : H →ₗ[ℝ] G) (A : F →ₗ[ℝ] H) (P : E →ₗ[ℝ] F) :
    (W₀ + B.comp A).comp P = W₀.comp P + B.comp (A.comp P) := by
  rw [LinearMap.add_comp, LinearMap.comp_assoc]

end Adapters
