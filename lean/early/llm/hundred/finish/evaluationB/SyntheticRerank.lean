namespace SyntheticRerank

-- P439 第 3 页 Table 2：MiniLM 交叉编码重排器，零样本设置、MS MARCO DEV，指标 NDCG@10（越高越好）。
-- 按千分位缩放为 Nat：BM25 .234 → 234，人类回答微调 .155 → 155，ChatGPT 合成回答微调 .267 → 267。
def bm25NdcgAtTen : Nat := 234
def miniLmHumanNdcgAtTen : Nat := 155
def miniLmChatGptNdcgAtTen : Nat := 267

-- 合成数据微调优于人类数据微调：差 112 个千分位单位（即 NDCG@10 提升 0.112），并超过 BM25；人类微调版反低于 BM25。
theorem chatGptFinetuningBeatsHumanAndBm25 :
    miniLmChatGptNdcgAtTen - miniLmHumanNdcgAtTen = 112 ∧
    miniLmChatGptNdcgAtTen > bm25NdcgAtTen ∧
    miniLmHumanNdcgAtTen < bm25NdcgAtTen ∧
    miniLmChatGptNdcgAtTen - bm25NdcgAtTen = 33 := by
  decide

end SyntheticRerank
