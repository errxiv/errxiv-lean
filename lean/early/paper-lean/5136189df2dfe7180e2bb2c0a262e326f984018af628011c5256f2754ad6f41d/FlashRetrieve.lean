import FlashBounds
import FlashThresholds
import FlashCosts

/-! # 跳过整块，为什么还能保住前 k 个结果？
把索引上界、查询权重和已有候选串在一起，即可推出安全剪枝。
这里使用精确分数；GPU 延迟与吞吐由实验检验。 -/

namespace FlashRetrieve

variable {Doc Term : Type*}

/-- 已有 k 个达标候选，且块上界严格低于门槛，即可跳过整块。 -/
theorem skipFromPostings (docs block witnesses : Finset Doc) (terms : Finset Term)
    (weight bound : Term → ℝ) (impact : Doc → Term → ℝ) (k : ℕ) (θ : ℝ)
    (hw : ∀ t ∈ terms, 0 ≤ weight t)
    (hm : ∀ d ∈ block, ∀ t ∈ terms, impact d t ≤ bound t)
    (hs : witnesses ⊆ docs) (hc : k ≤ witnesses.card)
    (hscores : ∀ d ∈ witnesses, θ ≤ ∑ t ∈ terms, weight t * impact d t)
    (cut : (∑ t ∈ terms, weight t * bound t) < θ) :
    ∀ d ∈ block, ¬ eligible docs (fun d => ∑ t ∈ terms, weight t * impact d t) k d := by
  intro d inBlock
  -- 把每一项的安全上界加起来，得到这个文档的总分上界。
  have bounded := blockBound terms weight (impact d) bound hw (hm d inBlock)
  -- 整块的上界严格低于门槛，因此这个文档也达不到门槛。
  have below := lt_of_le_of_lt bounded cut
  -- 已有至少 k 个文档达到门槛，这个文档便无法进入前 k。
  exact thresholdSafe docs witnesses _ k θ hs hc hscores d below

end FlashRetrieve
