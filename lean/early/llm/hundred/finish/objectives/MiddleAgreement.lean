import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

namespace MiddleAgreement

-- 论文 p.6 的 agreement 正则用总变差 D = (1/2)Σ_{z∈V}|p→(z|x<i) − p←(z|x>i)|（式 (1) 中权重 β = 0.1）。
-- 有限词表 V 上的严谨单项形式：概率为 ℝ，无额外缩放；两模型逐词预测相同时该总变差项为 0。
noncomputable def totalVariationOnVocab (V : Finset Nat) (forward backward : Nat → ℝ) : ℝ :=
  (∑ z ∈ V, |forward z - backward z|) / 2

theorem identical_predictions_give_zero_total_variation
    (V : Finset Nat) (forward backward : Nat → ℝ)
    (hAgree : ∀ z ∈ V, forward z = backward z) :
    totalVariationOnVocab V forward backward = 0 := by
  have hSum : ∑ z ∈ V, |forward z - backward z| = 0 := by
    refine Finset.sum_eq_zero ?_
    intro z hz
    simp [hAgree z hz]
  simp [totalVariationOnVocab, hSum]

end MiddleAgreement
