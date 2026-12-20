namespace RecInstructions

-- P223 物理页5 表2：细粒度指令 252,730 条 = 偏好描述 151,638 + 决策意图 101,092。
-- 粗粒度模板 39 条 = 偏好类 17 + 意图类 9 + 组合类 13；单位均为“条指令”，不是词数（平均长度另为 23.5/41.4 词）。
def fineGrainedPreferenceInstructions : Nat := 151638
def fineGrainedIntentionInstructions : Nat := 101092
def fineGrainedTotalInstructions : Nat := 252730

def coarsePreferenceTemplates : Nat := 17
def coarseIntentionTemplates : Nat := 9
def coarseCombinedTemplates : Nat := 13
def coarseTotalTemplates : Nat := 39

theorem instruction_counts_match_table2 :
    fineGrainedPreferenceInstructions + fineGrainedIntentionInstructions
      = fineGrainedTotalInstructions
    ∧ coarsePreferenceTemplates + coarseIntentionTemplates + coarseCombinedTemplates
      = coarseTotalTemplates := by
  decide

end RecInstructions
