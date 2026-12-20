import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic.Ring

theorem piperSelectedProof :
  (∀ (f : ℂ → ℂ) (c z : ℂ) (R : ℝ),
    DifferentiableOn ℂ f (Metric.closedBall c R) →
    z ∈ Metric.ball c R →
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * circleIntegral (fun w => f w / (w - z)) c R = f z) :=
  (by
    intro f c z R hf hz
    have h : DiffContOnCl ℂ f (Metric.ball c R) :=
      (hf.mono Metric.closure_ball_subset_closedBall).diffContOnCl
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using h.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hz)
