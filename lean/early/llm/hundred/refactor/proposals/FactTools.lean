import PaperTables

-- FactTool (Chern et al. 2023), Table 2: task → external evidence type.
namespace FactTools

inductive FactTask
  | kbBasedQA
  | codeGeneration
  | mathProblems
  | sciLitReview
  deriving DecidableEq

inductive Evidence
  | webSearchedResults
  | pythonLibrary
  | calculator
  | googleScholar
  deriving DecidableEq

def evidenceFor : FactTask → Evidence
  | .kbBasedQA => .webSearchedResults
  | .codeGeneration => .pythonLibrary
  | .mathProblems => .calculator
  | .sciLitReview => .googleScholar

-- Anonymous constructors keep the same terms; `decide` still checks the whole table.
table_fact table2_tasks_require_distinct_evidence_types :
    evidenceFor .kbBasedQA = .webSearchedResults
    ∧ evidenceFor .mathProblems = .calculator
    ∧ evidenceFor .kbBasedQA ≠ evidenceFor .mathProblems
    ∧ evidenceFor .codeGeneration = .pythonLibrary
    ∧ evidenceFor .sciLitReview = .googleScholar
    ∧ evidenceFor .codeGeneration ≠ evidenceFor .sciLitReview
    ∧ evidenceFor .kbBasedQA ≠ evidenceFor .codeGeneration
    ∧ evidenceFor .mathProblems ≠ evidenceFor .sciLitReview

end FactTools
