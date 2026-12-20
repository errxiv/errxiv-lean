import PaperTables

-- Self-Planning (Jiang et al. 2024): pass@10 相对 Direct / CodeCoT 的增益。
namespace SelfPlanning

int_observations selfPlanningPassAt10 = 763, directPassAt10 = 750, codeCoTPassAt10 = 686

table_fact selfPlanningPassAt10GainOverDirectAndCodeCoT :
    (763 : Int) - 750 = 13 ∧ (763 : Int) - 686 = 77

end SelfPlanning
