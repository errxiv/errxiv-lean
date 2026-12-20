import Mathlib.Analysis.SpecialFunctions.Exp

-- Draft.lean
-- 在线 softmax / FlashAttention 指数分块（Milakov & Gimelshein 2018; Dao et al. 2022）。
namespace P004
namespace OnlineSoftmax

lemma exp_rescale (a m m' : ℝ) :
    Real.exp (a - m) * Real.exp (m - m') = Real.exp (a - m') := by
  rw [← Real.exp_add]; ring_nf

noncomputable abbrev weightedExp (A : Finset ℕ) (s v : ℕ → ℝ) (m : ℝ) : ℝ :=
  Finset.sum A (fun i => v i * Real.exp (s i - m))

lemma weightedExp_merge (A B : Finset ℕ) (h : Disjoint A B) (s v : ℕ → ℝ) (m₁ m₂ m' : ℝ) :
    weightedExp A s v m₁ * Real.exp (m₁ - m') + weightedExp B s v m₂ * Real.exp (m₂ - m')
      = weightedExp (A ∪ B) s v m' := by
  simp only [weightedExp, Finset.sum_mul, mul_assoc, exp_rescale]
  rw [Finset.sum_union h]

theorem online_normalizer_rescale (x : ℕ → ℝ) (n : ℕ) (m d : ℝ)
    (hd : d = Finset.sum (Finset.range n) (fun j => Real.exp (x j - m))) :
    d * Real.exp (m - max m (x n)) + Real.exp (x n - max m (x n))
      = Finset.sum (Finset.range (n + 1)) (fun j => Real.exp (x j - max m (x n))) := by
  rw [hd, Finset.sum_mul, Finset.sum_range_succ]
  simp only [exp_rescale]

end OnlineSoftmax
end P004

-- Transfer.lean
namespace RabeStaats
namespace AttentionMerge

open P004.OnlineSoftmax

/-- Two-block merge of the attention numerator (Rabe–Staats p.2 eq. (1), p.4 rescale-then-merge),
proved for one real value coordinate. `A`, `B` are disjoint finite index blocks; `m₁`, `m₂` are the
block reference scores and `N₁`, `N₂` the block numerators relative to those references.
Merging with reference `max m₁ m₂` gives exactly the numerator of the union block. -/
theorem two_block_weighted_numerator
    (s v : ℕ → ℝ) (A B : Finset ℕ) (hAB : Disjoint A B)
    (m₁ m₂ N₁ N₂ : ℝ)
    (hN₁ : N₁ = weightedExp A s v m₁)
    (hN₂ : N₂ = weightedExp B s v m₂) :
    N₁ * Real.exp (m₁ - max m₁ m₂) + N₂ * Real.exp (m₂ - max m₁ m₂)
      = weightedExp (A ∪ B) s v (max m₁ m₂) := by
  rw [hN₁, hN₂, weightedExp_merge A B hAB s v m₁ m₂ _]

end AttentionMerge
end RabeStaats

-- FlashTwo.lean
-- FlashAttention-2 (Dao 2023): 两块在线 softmax 输出的重标定合并。
namespace FlashTwoP007

open P004.OnlineSoftmax

theorem flash2_two_block_output (A B : Finset ℕ) (hdis : Disjoint A B)
    (s v : ℕ → ℝ) (m₁ m₂ m' : ℝ) :
    (weightedExp A s v m₁ * Real.exp (m₁ - m') + weightedExp B s v m₂ * Real.exp (m₂ - m'))
      / (weightedExp A s (fun _ => 1) m₁ * Real.exp (m₁ - m')
          + weightedExp B s (fun _ => 1) m₂ * Real.exp (m₂ - m'))
      = weightedExp (A ∪ B) s v m' / weightedExp (A ∪ B) s (fun _ => 1) m' := by
  rw [weightedExp_merge A B hdis s v m₁ m₂ m',
    weightedExp_merge A B hdis s (fun _ => 1) m₁ m₂ m']

end FlashTwoP007

-- MixShared.lean
open P004.OnlineSoftmax


/-- p.2 (1)(2), p.3 (3): ideal reals, fixed routing, fixed output coordinate. -/
theorem P004.Mixtral.top2_shift_invariant (a b u v m : ℝ) :
    (Real.exp a * u + Real.exp b * v) / (Real.exp a + Real.exp b) =
    (Real.exp (a - m) * u + Real.exp (b - m) * v) /
      (Real.exp (a - m) + Real.exp (b - m)) := by
  have h : ∀ z : ℝ, Real.exp (z - m) = Real.exp z * Real.exp (-m) := fun z => by
    simpa using (exp_rescale z 0 m).symm
  rw [h a, h b, ← add_mul]
  field_simp
  ring


-- RagShared.lean
namespace P004


/-- RAG-Token 单步边际（Lewis et al. 第 3 页 §2.1、第 4 页 §2.5）：`A`、`B` 是已选 top-k 文档集的二块划分（分块只是实现手段），`s` 为检索分数、`g z` 为固定位置与前缀下的每文档生成概率权值，两块各按 `m₁`、`m₂` 压缩后统一重标定到参考 `0`，再除以同一参考 `0` 尺度下给定的固定分母 `Z`（可含候选集外质量，top-k 只截分子、不重新归一化）。 -/
theorem RagToken.rag_token_merge (A B : Finset ℕ) (h : Disjoint A B) (s g : ℕ → ℝ)
    (m₁ m₂ Z : ℝ) :
    (∑ z ∈ A, g z * Real.exp (s z - m₁)) * Real.exp m₁ / Z
      + (∑ z ∈ B, g z * Real.exp (s z - m₂)) * Real.exp m₂ / Z
    = (∑ z ∈ A ∪ B, g z * Real.exp (s z)) / Z := by
  rw [← add_div]
  refine congrArg (· / Z) ?_
  simpa only [OnlineSoftmax.weightedExp, sub_zero] using
    OnlineSoftmax.weightedExp_merge A B h s g m₁ m₂ 0


end P004

-- FlashRow.lean
namespace RabeStaats
namespace AttentionMerge

open P004.OnlineSoftmax

/-- FlashAttention (Dao–Fu–Ermon–Rudra–Ré), p.4–5, Algorithm 1 lines 11–12, for **one row and one
value coordinate**.

`A` is the set of key indices already consumed, `B` the current key block (`Disjoint A B`).
`s i` is the score of key `i` in the fixed row, `v i` its value in the fixed coordinate.
`m₁, m₂` are the two reference scores (in the algorithm: the running `mᵢ` and the block `m̃ᵢⱼ`),
`ℓ₁, ℓ₂` the block normalizers relative to those references, and `O₁, O₂` the **already normalized**
block outputs, i.e. `O = (∑ v·exp(s−m)) / ℓ`.

Under the explicit nonvanishing conditions `ℓ₁ ≠ 0`, `ℓ₂ ≠ 0`, rescaling the two normalized outputs
by `ℓ·exp(m − max m₁ m₂)` and dividing by the merged normalizer `ℓ_new` (line 11) reproduces exactly
the softmax-weighted value coordinate of the union block (line 12, and the correctness statement of
Theorem 1 restricted to one coordinate).

This is one step beyond `two_block_weighted_numerator`: that lemma merges *unnormalized* numerators;
here we first un-normalize (`ℓ * O`), merge, and then re-normalize by `ℓ_new`. Both merges are the
same `P004.OnlineSoftmax.weightedExp_merge`, called with `v` and with the value `1`. -/
theorem merged_row_coordinate
    (s v : ℕ → ℝ) (A B : Finset ℕ) (hAB : Disjoint A B)
    (m₁ m₂ ℓ₁ ℓ₂ O₁ O₂ : ℝ)
    (hℓ₁ : ℓ₁ = Finset.sum A (fun i => Real.exp (s i - m₁)))
    (hℓ₂ : ℓ₂ = Finset.sum B (fun i => Real.exp (s i - m₂)))
    (hO₁ : O₁ = weightedExp A s v m₁ / ℓ₁)
    (hO₂ : O₂ = weightedExp B s v m₂ / ℓ₂)
    (hℓ₁ne : ℓ₁ ≠ 0) (hℓ₂ne : ℓ₂ ≠ 0) :
    (ℓ₁ * Real.exp (m₁ - max m₁ m₂) * O₁ + ℓ₂ * Real.exp (m₂ - max m₁ m₂) * O₂)
        / (ℓ₁ * Real.exp (m₁ - max m₁ m₂) + ℓ₂ * Real.exp (m₂ - max m₁ m₂))
      = weightedExp (A ∪ B) s v (max m₁ m₂)
          / Finset.sum (A ∪ B) (fun i => Real.exp (s i - max m₁ m₂)) := by
  -- Un-normalize (`O * ℓ`) and merge the numerators; merge again at value `1` for the normalizer.
  have hnum := two_block_weighted_numerator s v A B hAB m₁ m₂ (O₁ * ℓ₁) (O₂ * ℓ₂)
    ((eq_div_iff hℓ₁ne).mp hO₁) ((eq_div_iff hℓ₂ne).mp hO₂)
  have hden := two_block_weighted_numerator s (fun _ => (1 : ℝ)) A B hAB m₁ m₂ ℓ₁ ℓ₂
    (by simpa only [weightedExp, one_mul] using hℓ₁)
    (by simpa only [weightedExp, one_mul] using hℓ₂)
  simp only [weightedExp, one_mul] at hden
  -- Both sides are now the same quotient; `ring` fixes the factor order.
  rw [hden, ← hnum]
  ring

end AttentionMerge
end RabeStaats
