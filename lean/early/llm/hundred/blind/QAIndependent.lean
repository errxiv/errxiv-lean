import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.LinearMap.Basic

namespace QALoRA

variable {X H R Y : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup H] [Module ℝ H]
  [AddCommGroup R] [Module ℝ R] [AddCommGroup Y] [Module ℝ Y]

theorem qalora_forward (W : X →ₗ[ℝ] Y) (B : R →ₗ[ℝ] Y) (A : H →ₗ[ℝ] R) (P : X →ₗ[ℝ] H) (x : X) :
    (W + B.comp (A.comp P)) x = W x + B (A (P x)) := rfl
