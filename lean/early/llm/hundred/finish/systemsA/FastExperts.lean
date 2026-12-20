import Mathlib.Analysis.SpecialFunctions.Exp

namespace FastExperts

open BigOperators

-- FastMoE 论文印刷页 3 的 Algorithm 1：输出 y 只对被路由选中的专家累加 score_i * E_i(x)，门控权重记为任意 w。
-- 故对任意有限路由集合 S，只要两组专家输出在 S 上逐点相等，加权和就相等；S 之外的专家（含未选中者）不影响该层输出。

theorem routedWeightedSumCongr {ι : Type} (S : Finset ι) (w : ι → ℝ)
    (expertOutput₁ expertOutput₂ : ι → ℝ)
    (hagree : ∀ i ∈ S, expertOutput₁ i = expertOutput₂ i) :
    ∑ i ∈ S, w i * expertOutput₁ i = ∑ i ∈ S, w i * expertOutput₂ i := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [hagree i hi]

end FastExperts
