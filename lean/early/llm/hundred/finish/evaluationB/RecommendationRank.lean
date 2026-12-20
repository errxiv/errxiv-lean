namespace RecommendationRank

-- P437 第 7 页 Table 2：随机检索候选（含真值物品）上的 NDCG@k，按百分之一百分点缩放为 Nat（18.28 → 1828）。
-- 数据集 ML-1M，zero-shot LLM 排序三种提示策略：Sequential、Recency-Focused、In-Context Learning。
def sequentialNdcgMl1m : List Nat := [1828, 3635, 4285, 4902]
def recencyFocusedNdcgMl1m : List Nat := [1957, 3773, 4423, 5001]
def inContextNdcgMl1m : List Nat := [2177, 3959, 4583, 5162]

-- 对应 Observation 1：在 ML-1M 上两种专门提示在 k=1,5,10,20 四个截断处均严格优于默认顺序提示。
theorem designedPromptingsBeatSequentialOnMl1m :
    (List.zip sequentialNdcgMl1m recencyFocusedNdcgMl1m).all (fun p => p.1 < p.2) = true ∧
    (List.zip sequentialNdcgMl1m inContextNdcgMl1m).all (fun p => p.1 < p.2) = true ∧
    inContextNdcgMl1m.head! - sequentialNdcgMl1m.head! = 349 := by
  decide

end RecommendationRank
