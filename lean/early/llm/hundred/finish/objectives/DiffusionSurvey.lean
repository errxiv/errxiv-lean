import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace DiffusionSurvey

-- 论文 p.12“Model Formulations”段：DDPM 前向为马尔可夫链，由转移核逐步加噪。
-- 两状态核抽象（概率为无量纲实数，每行和为 1）：连续两步复合核的行和仍为 1，只声明核组合推论。
structure TwoStateKernel where
  p00 : ℝ
  p01 : ℝ
  p10 : ℝ
  p11 : ℝ
  row0 : p00 + p01 = 1
  row1 : p10 + p11 = 1

def twoStepFrom0To0 (k : TwoStateKernel) : ℝ := k.p00 * k.p00 + k.p01 * k.p10

def twoStepFrom0To1 (k : TwoStateKernel) : ℝ := k.p00 * k.p01 + k.p01 * k.p11

theorem two_step_row_sum_is_one (k : TwoStateKernel) :
    twoStepFrom0To0 k + twoStepFrom0To1 k = 1 := by
  have hFactor :
      twoStepFrom0To0 k + twoStepFrom0To1 k
        = k.p00 * (k.p00 + k.p01) + k.p01 * (k.p10 + k.p11) := by
    simp only [twoStepFrom0To0, twoStepFrom0To1]
    ring
  rw [hFactor, k.row0, k.row1]
  simpa only [mul_one] using k.row0

end DiffusionSurvey
