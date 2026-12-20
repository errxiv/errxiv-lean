namespace SelfPlanning

-- 物理页 P170（正文 p.8）Table 2：HumanEval 上 Pass@10（%）为 Self-planning 76.3、Direct 75.0、Code CoT 68.6。
-- 整数单位取 0.1 个百分点，故同一 k=10 的差为 13 与 77，即 1.3 与 7.7 个百分点（Code CoT 低于 Direct）。
theorem selfPlanningPassAt10GainOverDirectAndCodeCoT :
    (763 : Int) - 750 = 13 ∧ (763 : Int) - 686 = 77 := by
  decide

end SelfPlanning
