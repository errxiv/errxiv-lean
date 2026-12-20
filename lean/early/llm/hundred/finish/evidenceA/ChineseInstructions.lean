namespace ChineseInstructions

-- 物理页 P326（正文 p.5）Table 2：同为 LLaMA-EXT 基座、同一 Score_w/o_others（宏平均，排除 math 与 code，取值 0–1）。
-- 以 0.001 分为整数单位：zh(alpaca-3.5&4)+sharegpt+belle-3.5 为 762、zh(alpaca-3.5&4)+sharegpt 为 670，数据量一档差 92（0.092）；
-- 同页语言分布对照 zh(alpaca-3.5&4) 679 与 en(alpaca-3.5&4) 659 差 20（0.020）。
theorem belleDataQuantityAndZhEnScoreGaps :
    (762 : Int) - 670 = 92 ∧ (679 : Int) - 659 = 20 := by
  decide

end ChineseInstructions
