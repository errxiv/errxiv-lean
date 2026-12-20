namespace InstructionSurvey

-- P364 物理页4 表1：Entity Typing 行的前提为“Trump 2017–2021 任第45任美国总统”。
-- 假设“Donald Trump is a politician”标 D（正确），“is a journalist”标 %（错误）；此处只声称该给定标签映射，不声称真实世界判定。
inductive NliLabel | correct | incorrect
  deriving DecidableEq

inductive EntityTypingHypothesis | politician | journalist
  deriving DecidableEq

def trumpPremiseId : Nat := 1

def entityTypingTableLabel : Nat → EntityTypingHypothesis → NliLabel
  | 1, EntityTypingHypothesis.politician => NliLabel.correct
  | 1, EntityTypingHypothesis.journalist => NliLabel.incorrect
  | _, _ => NliLabel.incorrect

theorem trump_entity_typing_label_mapping :
    entityTypingTableLabel trumpPremiseId EntityTypingHypothesis.politician = NliLabel.correct
    ∧ entityTypingTableLabel trumpPremiseId EntityTypingHypothesis.journalist = NliLabel.incorrect
    ∧ entityTypingTableLabel trumpPremiseId EntityTypingHypothesis.politician
      ≠ entityTypingTableLabel trumpPremiseId EntityTypingHypothesis.journalist := by
  decide

end InstructionSurvey
