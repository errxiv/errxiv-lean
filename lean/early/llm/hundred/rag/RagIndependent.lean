import Mathlib.Analysis.SpecialFunctions.Exp

namespace P004
namespace RagToken

/-- RAG-Token 单步边际（Lewis et al. 第 3 页 §2.1、第 4 页 §2.5）：`A`、`B` 是已选 top-k 文档集的二块划分（分块只是实现手段），`s` 为检索分数、`g z` 为固定位置与前缀下的每文档生成概率权值，两块各按 `m₁`、`m₂` 压缩后统一重标定到参考 `0`，再除以同一参考 `0` 尺度下给定的固定分母 `Z`（可含候选集外质量，top-k 只截分子、不重新归一化）；本文件不依赖 Draft。 -/
theorem rag_token_merge (A B : Finset ℕ) (h : Disjoint A B) (s g : ℕ → ℝ)
    (m₁ m₂ Z : ℝ) :
    (∑ z ∈ A, g z * Real.exp (s z - m₁)) * Real.exp m₁ / Z
      + (∑ z ∈ B, g z * Real.exp (s z - m₂)) * Real.exp m₂ / Z
    = (∑ z ∈ A ∪ B, g z * Real.exp (s z)) / Z := by
  have hres : ∀ (a : ℕ) (m : ℝ),
      g a * Real.exp (s a - m) * Real.exp m = g a * Real.exp (s a) := by
    intro a m
    rw [mul_assoc, ← Real.exp_add, sub_add_cancel]
  rw [← add_div, Finset.sum_mul, Finset.sum_mul]
  simp only [hres]
  rw [Finset.sum_union h]

end RagToken
end P004
