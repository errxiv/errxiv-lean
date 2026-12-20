namespace SummaryJudge

-- 物理页 P027（正文 p.4）Table 1（SummEval）：Spearman ρ，无量纲，范围 [-1,1]，整数单位取 0.001。
-- 同一 relevance 维度、同一 sample 层次：ChatGPT 0.433 对 ROUGE-1 0.326 差 107；同一 coherence 维度、system 层次：ChatGPT 0.832 对 BARTScore_cnn_s_h 0.700 差 132。
theorem chatGptSpearmanGapsOnSummEval :
    (433 : Int) - 326 = 107 ∧ (832 : Int) - 700 = 132 := by
  decide

end SummaryJudge
