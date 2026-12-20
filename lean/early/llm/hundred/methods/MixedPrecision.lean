import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp

/-!
Mixed Precision Training (P204), PDF p.4: "Weight gradients must be unscaled before weight
update to maintain the update magnitudes as in FP32 training.  It is simplest to perform
this unscaling right after the backward pass but before gradient clipping or any other
gradient-related computations."

Boundary: ideal real gradients and a real scaling factor `S`.  Loss scaling multiplies every
gradient by `S` (chain rule); unscaling before the weight update reproduces the FP32 SGD
update exactly.  Algebraically `S ≠ 0` suffices; the paper's loss-scaling reading is `S > 0`
(constant factors from 8 to 32K).  Nothing about FP16 representability, underflow, rounding
error, or the ordering of clipping is claimed or proved here.
-/

namespace MixedPrecisionP204

/-- One SGD step with learning rate `η` on the gradient actually used. -/
noncomputable def sgdUpdate (w η g : ℝ) : ℝ := w - η * g

/-- Scale the gradient by `S` in the backward pass, then unscale by `S` before the update. -/
noncomputable def scaledUnscaledUpdate (w η g S : ℝ) : ℝ := sgdUpdate w η (S * g / S)

/-- p.4: scaling and then unscaling before the weight update leaves the SGD update exactly
as in FP32. -/
theorem loss_scaling_update_invariant (w η g S : ℝ) (hS : S ≠ 0) :
    scaledUnscaledUpdate w η g S = sgdUpdate w η g := by
  unfold scaledUnscaledUpdate sgdUpdate
  field_simp [hS]

end MixedPrecisionP204
