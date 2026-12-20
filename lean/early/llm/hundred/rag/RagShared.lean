import Draft

namespace P004
namespace RagToken

/-- RAG-Token 单步边际（Lewis et al. 第 3 页 §2.1、第 4 页 §2.5）：`A`、`B` 是已选 top-k 文档集的二块划分（分块只是实现手段），`s` 为检索分数、`g z` 为固定位置与前缀下的每文档生成概率权值，两块各按 `m₁`、`m₂` 压缩后统一重标定到参考 `0`，再除以同一参考 `0` 尺度下给定的固定分母 `Z`（可含候选集外质量，top-k 只截分子、不重新归一化）。 -/
theorem rag_token_merge (A B : Finset ℕ) (h : Disjoint A B) (s g : ℕ → ℝ)
    (m₁ m₂ Z : ℝ) :
    (∑ z ∈ A, g z * Real.exp (s z - m₁)) * Real.exp m₁ / Z
      + (∑ z ∈ B, g z * Real.exp (s z - m₂)) * Real.exp m₂ / Z
    = (∑ z ∈ A ∪ B, g z * Real.exp (s z)) / Z := by
  rw [← add_div]
  refine congrArg (· / Z) ?_
  simpa only [OnlineSoftmax.weightedExp, sub_zero] using
    OnlineSoftmax.weightedExp_merge A B h s g m₁ m₂ 0

end RagToken
end P004
