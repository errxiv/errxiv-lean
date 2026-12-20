namespace PromptRanker

-- 物理页 P243（正文 p.3）Table 1：NQ 数据集、BM25 检索、T0-3B 重排、ACC@20（%）：Null Prompt 73.1、Co-Prompt 75.0、Manual Prompt 75.7。
-- 整数单位为 0.1 个百分点：Co-Prompt 比 Null Prompt 高 19（1.9 个百分点），但仍比 Manual Prompt 低 7（0.7 个百分点）。
theorem coPromptVersusNullAndManualOnNqBm25Acc20 :
    (750 : Int) - 731 = 19 ∧ (757 : Int) - 750 = 7 := by
  decide

end PromptRanker
