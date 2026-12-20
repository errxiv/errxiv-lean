import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic

/-!
InstructGPT (P020), PDF p.9, Equation (2):
`objective(φ) = E_{(x,y)~D_{π^RL}}[ r_θ(x,y) - β log(π^RL_φ(y|x)/π^SFT(y|x)) ] + γ E_{x~D_pretrain}[log π^RL_φ(x)]`.

Boundary: a SINGLE fixed prompt `x` and completion `y`, i.e. the sampled per-token log-ratio
penalty inside the expectation, over the exact reals.  At `π^RL = π^SFT > 0` the sampled KL
penalty vanishes for every `β` while the reward term survives unchanged.  Nothing about
expectations, PPO, the pretraining mixture coefficient `γ`, or reward-model training.
-/

namespace RlhfPenaltyP020

/-- The reward-plus-KL-penalty summand of Eq. (2) at one `(x, y)`. -/
noncomputable def sampleObjective (β r pRL pSFT : ℝ) : ℝ :=
  r - β * Real.log (pRL / pSFT)

/-- Eq. (2) at `π^RL = π^SFT > 0`: the log-ratio is `0`, so the sampled KL penalty is zero
and the summand equals the reward-model score `r`. -/
theorem sampleObjective_at_sft (β r p : ℝ) (hp : 0 < p) :
    Real.log (p / p) = 0 ∧ sampleObjective β r p p = r := by
  have hlog : Real.log (p / p) = 0 := by
    rw [div_self hp.ne']
    exact Real.log_one
  refine ⟨hlog, ?_⟩
  simp only [sampleObjective, hlog, mul_zero, sub_zero]

end RlhfPenaltyP020
