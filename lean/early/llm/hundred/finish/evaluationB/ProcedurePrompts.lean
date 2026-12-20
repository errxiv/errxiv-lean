namespace ProcedurePrompts

-- P371 第 6 页 Table 1：每数据集随机 200 个任务、3 名标注者平均的 Win/Tie/Lose 百分比（TIP 相对基线）。
-- 取同一列 Plan Accuracy 的 Win（越高越好），按百分之一百分点记为 Nat；WikiPlan 与 RecipePlan 分开比较。
def wikiplanPlanAccuracyWin : List Nat := [6199, 6229, 6119, 6173, 6041, 6148]
def recipeplanPlanAccuracyWin : List Nat := [6366, 6290, 6211, 6238, 6230, 6285]

-- 原文称四个维度胜率均超过 60%：此处核验 Plan Accuracy 列在两数据集全部六个基线上均 > 60%。
theorem tipPlanAccuracyWinAboveSixtyPercent :
    wikiplanPlanAccuracyWin.all (fun w => 6000 < w) = true ∧
    recipeplanPlanAccuracyWin.all (fun w => 6000 < w) = true ∧
    wikiplanPlanAccuracyWin.minimum? = some 6041 ∧
    recipeplanPlanAccuracyWin.minimum? = some 6211 := by
  decide

end ProcedurePrompts
