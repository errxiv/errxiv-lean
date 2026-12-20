namespace HallucinationTypes

-- P487 物理页4 表1 定义输入冲突、上下文冲突、事实冲突三类幻觉；第一例摘要中输入人名 Hill 被生成成 Lucas。
-- 该实例的冲突对象是任务输入（人名 Hill⇒Lucas），故归为输入冲突，与上下文冲突、事实冲突两类均不同。
inductive HallucinationType
  | inputConflicting
  | contextConflicting
  | factConflicting
  deriving DecidableEq

def summarizationInputName : String := "Hill"
def summarizationGeneratedName : String := "Lucas"

def hillSummaryCaseType : HallucinationType :=
  if summarizationInputName = summarizationGeneratedName
  then HallucinationType.factConflicting
  else HallucinationType.inputConflicting

theorem hill_summary_case_is_input_conflicting_and_types_differ :
    summarizationInputName ≠ summarizationGeneratedName
    ∧ hillSummaryCaseType = HallucinationType.inputConflicting
    ∧ hillSummaryCaseType ≠ HallucinationType.contextConflicting
    ∧ hillSummaryCaseType ≠ HallucinationType.factConflicting
    ∧ HallucinationType.inputConflicting ≠ HallucinationType.contextConflicting
    ∧ HallucinationType.contextConflicting ≠ HallucinationType.factConflicting := by
  decide

end HallucinationTypes
