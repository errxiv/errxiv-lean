import PaperTables

-- Instruction-tuning survey: entity-typing NLI labels for the Trump premise.
-- Both premise-1 branches are kept verbatim so the equation compiler produces
-- exactly the original case split and reduction behaviour.
namespace InstructionSurvey

inductive NliLabel | correct | incorrect
  deriving DecidableEq

inductive EntityTypingHypothesis | politician | journalist
  deriving DecidableEq

observations Nat trumpPremiseId = 1

def entityTypingTableLabel : Nat → EntityTypingHypothesis → NliLabel
  | 1, .politician => .correct
  | 1, .journalist => .incorrect
  | _, _ => .incorrect

table_fact trump_entity_typing_label_mapping :
    entityTypingTableLabel trumpPremiseId .politician = .correct
    ∧ entityTypingTableLabel trumpPremiseId .journalist = .incorrect
    ∧ entityTypingTableLabel trumpPremiseId .politician
      ≠ entityTypingTableLabel trumpPremiseId .journalist

end InstructionSurvey
