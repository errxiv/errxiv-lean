import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace PpoRatio

-- 论文 p.7 式 (15)：L = E[min(r Â, clip(r, 1 − ε, 1 + ε) Â)]，r 为新旧策略概率比（无量纲），ε 为裁剪超参。
-- 局部推论（去掉期望，逐样本）：Â > 0 且 r ≥ 1 + ε 时裁剪支胜出，目标值饱和为 (1 + ε)Â，与 r 再增大无关。
noncomputable def clippedSurrogate (ratio advantage ε : ℝ) : ℝ :=
  min (ratio * advantage) ((max (1 - ε) (min (1 + ε) ratio)) * advantage)

theorem positive_advantage_saturates_above_clip (ratio advantage ε : ℝ)
    (hAdv : 0 < advantage) (hε : 0 ≤ ε) (hRatio : 1 + ε ≤ ratio) :
    clippedSurrogate ratio advantage ε = (1 + ε) * advantage := by
  have hUpper : min (1 + ε) ratio = 1 + ε := min_eq_left hRatio
  have hLower : 1 - ε ≤ 1 + ε := by linarith
  have hClip : max (1 - ε) (min (1 + ε) ratio) = 1 + ε := by
    rw [hUpper]
    exact max_eq_right hLower
  have hLe : (1 + ε) * advantage ≤ ratio * advantage :=
    mul_le_mul_of_nonneg_right hRatio (le_of_lt hAdv)
  simp only [clippedSurrogate, hClip]
  exact min_eq_right hLe

end PpoRatio
