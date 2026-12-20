import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace DpoLimits

-- 论文 p.4 Theorem 1（式 2）在 β = 1 时的两偏导：∂L/∂x1 = −x2/(x1(x1+x2))，∂L/∂x2 = 1/(x1+x2)。
-- 以论文公式为前提（不重证求导），验证式 3 的有符号比率 = −x2/x1；x1,x2 为无量纲概率比，取正。
noncomputable def dpoPartialX1BetaOne (x1 x2 : ℝ) : ℝ :=
  -x2 / (x1 * (x1 + x2))

noncomputable def dpoPartialX2BetaOne (x1 x2 : ℝ) : ℝ :=
  1 / (x1 + x2)

theorem dpo_signed_ratio_beta_one (x1 x2 : ℝ) (hx1 : 0 < x1) (hx2 : 0 < x2) :
    dpoPartialX1BetaOne x1 x2 / dpoPartialX2BetaOne x1 x2 = -(x2 / x1) := by
  have hsum : 0 < x1 + x2 := add_pos hx1 hx2
  simp only [dpoPartialX1BetaOne, dpoPartialX2BetaOne]
  field_simp [ne_of_gt hx1, ne_of_gt hx2, ne_of_gt hsum] <;> ring

end DpoLimits
