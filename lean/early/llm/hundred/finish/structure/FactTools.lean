namespace FactTools

-- P236 物理页4 表2：KB-based QA 的证据是网络检索结果，Math Problems 是计算器，Code Generation 是 Python 库，Sci. Lit Review 是 Google Scholar。
-- 四种证据类型两两不同，因此这四个任务的事实性核验所需证据不可互换，尤其 KB-based QA 与 Math Problems。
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
  | FactTask.kbBasedQA => Evidence.webSearchedResults
  | FactTask.codeGeneration => Evidence.pythonLibrary
  | FactTask.mathProblems => Evidence.calculator
  | FactTask.sciLitReview => Evidence.googleScholar

theorem table2_tasks_require_distinct_evidence_types :
    evidenceFor FactTask.kbBasedQA = Evidence.webSearchedResults
    ∧ evidenceFor FactTask.mathProblems = Evidence.calculator
    ∧ evidenceFor FactTask.kbBasedQA ≠ evidenceFor FactTask.mathProblems
    ∧ evidenceFor FactTask.codeGeneration = Evidence.pythonLibrary
    ∧ evidenceFor FactTask.sciLitReview = Evidence.googleScholar
    ∧ evidenceFor FactTask.codeGeneration ≠ evidenceFor FactTask.sciLitReview
    ∧ evidenceFor FactTask.kbBasedQA ≠ evidenceFor FactTask.codeGeneration
    ∧ evidenceFor FactTask.mathProblems ≠ evidenceFor FactTask.sciLitReview := by
  decide

end FactTools
