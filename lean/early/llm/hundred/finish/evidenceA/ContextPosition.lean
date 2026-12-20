namespace ContextPosition

-- 物理页 P012（正文 p.5）Table 1：多文档问答的 closed-book 与 oracle 准确率（%），与 Figure 5 的答案位置实验无关。
-- 整数单位 0.1 个百分点：GPT-3.5-Turbo 由 56.1 升到 88.3，增量 322（32.2 个百分点）；LongChat-13B (16K) 由 35.0 升到 83.4，增量 484（48.4 个百分点）。
theorem oracleMinusClosedBookAccuracyGain :
    (883 : Int) - 561 = 322 ∧ (834 : Int) - 350 = 484 := by
  decide

end ContextPosition
