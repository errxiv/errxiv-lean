namespace ExpertAssistant

-- P118 物理页15：ChatGPT3.5 在 30 个改写查询上，函数 93.3%、function usages 96.6%、running examples 43.3%、explanations 60%。
-- 单位统一为千分点（93.3% = 933‰）以便整数精确计算；两个分差为 usages−functions = 33‰（3.3 个百分点）与 explanations−examples = 167‰（16.7 个百分点）。
def functionAccuracyPermille : Nat := 933
def functionUsageAccuracyPermille : Nat := 966
def runningExampleAccuracyPermille : Nat := 433
def explanationAccuracyPermille : Nat := 600

theorem four_object_accuracy_gaps_on_thirty_variations :
    functionUsageAccuracyPermille - functionAccuracyPermille = 33
    ∧ explanationAccuracyPermille - runningExampleAccuracyPermille = 167
    ∧ runningExampleAccuracyPermille < explanationAccuracyPermille
    ∧ explanationAccuracyPermille < functionAccuracyPermille
    ∧ functionAccuracyPermille < functionUsageAccuracyPermille := by
  decide

end ExpertAssistant
