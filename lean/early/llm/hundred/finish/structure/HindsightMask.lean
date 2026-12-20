import FastExperts

namespace HindsightMask

-- P034 物理页4：CoH 用 1_{O(x)} 把 hindsight feedback 位置的损失置零，非反馈输出位置构成有限集 S（指示值 1）。
-- 固定逐位置损失后，只要两个损失函数在 S 上逐点相等，S 上的损失和就相同；此处取权重恒为 1，调用项目引理。
theorem coh_nonfeedback_loss_sum_congr
    {ι : Type} (S : Finset ι) (tokenLoss₁ tokenLoss₂ : ι → ℝ)
    (hagree : ∀ i ∈ S, tokenLoss₁ i = tokenLoss₂ i) :
    ∑ i ∈ S, tokenLoss₁ i = ∑ i ∈ S, tokenLoss₂ i := by
  simpa using FastExperts.routedWeightedSumCongr S (fun _ => (1 : ℝ)) tokenLoss₁ tokenLoss₂ hagree

end HindsightMask
