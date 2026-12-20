import Mathlib.Analysis.SpecialFunctions.Exp

namespace HindsightMask

-- P034 物理页4：同一 CoH 掩码命题的独立复核，S 为非反馈输出位置集合，反馈位置权重 0 已被排除在 S 之外。
-- 固定逐位置损失，只用 Finset.sum_congr 逐点改写，不调用任何项目引理。
theorem coh_nonfeedback_loss_sum_congr
    {ι : Type} (S : Finset ι) (tokenLoss₁ tokenLoss₂ : ι → ℝ)
    (hagree : ∀ i ∈ S, tokenLoss₁ i = tokenLoss₂ i) :
    ∑ i ∈ S, tokenLoss₁ i = ∑ i ∈ S, tokenLoss₂ i := by
  apply Finset.sum_congr rfl
  intro i hi
  exact hagree i hi

end HindsightMask
