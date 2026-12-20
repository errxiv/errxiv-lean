import Mathlib.Data.Real.Basic

-- PPO (Schulman et al. 2017): 裁剪替代目标。
namespace PpoRatio

noncomputable def clippedSurrogate (ratio advantage ε : ℝ) : ℝ :=
  min (ratio * advantage) ((max (1 - ε) (min (1 + ε) ratio)) * advantage)

theorem positive_advantage_saturates_above_clip (ratio advantage ε : ℝ)
    (hAdv : 0 < advantage) (hε : 0 ≤ ε) (hRatio : 1 + ε ≤ ratio) :
    clippedSurrogate ratio advantage ε = (1 + ε) * advantage := by
  have hClip : max (1 - ε) (min (1 + ε) ratio) = 1 + ε := by
    rw [min_eq_left hRatio]
    exact max_eq_right (by linarith)
  simp only [clippedSurrogate, hClip]
  exact min_eq_right (mul_le_mul_of_nonneg_right hRatio hAdv.le)

end PpoRatio
