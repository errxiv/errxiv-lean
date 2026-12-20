namespace RobertaMask

-- 物理页 P165（正文 p.4）Table 1：BERT_BASE 重实现，5 个随机种子中位数；SQuAD 2.0 列为 F1，MNLI-m 与 SST-2 列为 accuracy（%）。
-- 整数单位 0.1 分：dynamic 减 static 在 SQuAD 2.0 为 +4（78.7 对 78.3）、MNLI-m 为 -3（84.0 对 84.3）、SST-2 为 +4（92.9 对 92.5），故并非各列普遍更优。
theorem dynamicMinusStaticMaskingPerColumn :
    (787 : Int) - 783 = 4 ∧ (840 : Int) - 843 = -3 ∧ (929 : Int) - 925 = 4 := by
  decide

end RobertaMask
