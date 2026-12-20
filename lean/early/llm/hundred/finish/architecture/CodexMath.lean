import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

-- p.12 Table 3（MIT 18.01 第 1 题）原函数 f(x) = x + |x|，绘图代码在 [-10, 10] 上取 100 个等距点（无量纲坐标）。
-- 在实数上核验分段结论：x ≥ 0 时 f(x) = 2x（斜率 2），x < 0 时 f(x) = 0，故 GPT-3 所称“斜率 1 的直线”不成立。
namespace CodexMath

/-- 原题函数 f(x) = x + |x|，定义在实数上。 -/
noncomputable def sketchFunction (x : ℝ) : ℝ :=
  x + |x|

theorem sketchFunction_nonneg_and_neg_branches (x : ℝ) :
    (0 ≤ x → sketchFunction x = 2 * x) ∧ (x < 0 → sketchFunction x = 0) := by
  constructor
  · intro hx
    show x + |x| = 2 * x
    rw [abs_of_nonneg hx]
    ring
  · intro hx
    show x + |x| = 0
    rw [abs_of_neg hx]
    ring

end CodexMath
