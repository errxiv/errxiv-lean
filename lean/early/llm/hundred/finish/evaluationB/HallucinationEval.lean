namespace HallucinationEval

-- P119 第 6 页：Table 2 为“诱发”幻觉率（open domain，越低越好），Table 3 为“识别”幻觉的准确率（摘要任务，越高越好）。
-- 两表指标不同不可混用；均按百分之一百分点缩放为 Nat：ChatGPT 47.19% 与 58.53%，Alpaca 7B 65.65% 与 20.63%。
def chatgptOpenDomainHallucinationRate : Nat := 4719
def chatgptSummarizationRecognitionAccuracy : Nat := 5853
def alpaca7bOpenDomainHallucinationRate : Nat := 6565
def alpaca7bSummarizationRecognitionAccuracy : Nat := 2063

-- ChatGPT 诱发幻觉更少且识别更准；其摘要识别 58.53% 仅略高于 50% 随机基线（不足 10 个百分点）。
theorem chatgptBothInducesLessAndRecognizesBetter :
    chatgptOpenDomainHallucinationRate < alpaca7bOpenDomainHallucinationRate ∧
    chatgptSummarizationRecognitionAccuracy > alpaca7bSummarizationRecognitionAccuracy ∧
    chatgptSummarizationRecognitionAccuracy > 5000 ∧
    chatgptSummarizationRecognitionAccuracy - 5000 < 1000 := by
  decide

end HallucinationEval
