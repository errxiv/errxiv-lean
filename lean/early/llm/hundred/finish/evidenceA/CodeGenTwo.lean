namespace CodeGenTwo

-- 物理页 P175（正文 p.7）Table 2：HumanEval 与 Infill-Single 均为 zero-shot 代码生成的 pass@1（%），两列同指标不混用。
-- 整数单位 0.01 个百分点：Decoder（causal）减 Prefix-LM 在 HumanEval 为 128（7.99 对 6.71），在 Infill-Single 为 426（43.37 对 39.11）。
theorem causalDecoderMinusPrefixLmPassAt1 :
    (799 : Int) - 671 = 128 ∧ (4337 : Int) - 3911 = 426 := by
  decide

end CodeGenTwo
