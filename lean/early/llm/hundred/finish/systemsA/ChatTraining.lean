namespace ChatTraining

-- DeepSpeed-Chat 论文印刷页 2 的表 1（表题为单节点 8x A100 的训练时间与对应近似费用）：8x A100-80GB 行上 OPT-13B 为 9 小时 / 约 $290，OPT-30B 为 18 小时 / 约 $580。
-- 同一硬件行内比较，时间以 0.1 小时为整数单位、费用以美元整数计；差值为派生量：90 个 0.1 小时（即 9 小时）与 290 美元。

def opt13bTrainingInTenthHours : Nat := 90

def opt30bTrainingInTenthHours : Nat := 180

def opt13bCostInUSD : Nat := 290

def opt30bCostInUSD : Nat := 580

theorem opt30bMinusOpt13bReportedTimeAndCost :
    opt30bTrainingInTenthHours - opt13bTrainingInTenthHours = 90 ∧
      opt30bCostInUSD - opt13bCostInUSD = 290 := by
  decide

end ChatTraining
