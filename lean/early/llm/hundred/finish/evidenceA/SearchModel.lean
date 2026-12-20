namespace SearchModel

-- 物理页 P028（正文 p.10）Table 3：MS MARCO 列为 MRR@10、TREC DL 19/20 列为 NDCG@10，均已按百分数报告，整数单位 0.1 分。
-- 同一 TREC DL 19 列：Listwise rank + LLaMA_7b 72.9 对 E5large-v2 70.9 差 20（2.0 分）；同一 MS MARCO 列：41.7 对 BM25 18.4 差 233（23.3 分）。
theorem listwiseLlama7bGapsOnDl19AndMsMarco :
    (729 : Int) - 709 = 20 ∧ (417 : Int) - 184 = 233 := by
  decide

end SearchModel
