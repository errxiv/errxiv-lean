import PaperTables

-- DataAssistant.lean
namespace DataAssistant

-- P291 物理页7 §3.1.2：Dialogue Summarizer 的输入接口是最新用户话语、历史对话、当前 micro-agent 回复三项，输出新摘要。
-- 原文未声称生成是确定函数，故把 summarizer 抽象为“固定同一次模型与固定随机性（解码设置）”下的接口；只结论摘要由这三项输入决定，不假设摘要正确。
structure DialogueState where
  history : Nat
  latestUtterance : Nat
  agentResponse : Nat

def summarizerInput (s : DialogueState) : Nat × Nat × Nat :=
  (s.latestUtterance, s.history, s.agentResponse)

theorem summary_determined_by_three_inputs_under_fixed_model_and_randomness
    (summarizer : Nat × Nat × Nat → Nat)
    (s t : DialogueState)
    (hHist : s.history = t.history)
    (hUtt : s.latestUtterance = t.latestUtterance)
    (hResp : s.agentResponse = t.agentResponse) :
    summarizer (summarizerInput s) = summarizer (summarizerInput t) := by
  simp_all [summarizerInput]

end DataAssistant

-- FoundationSurvey.lean
-- Foundation-model survey, Table 1: architecture / embedding / pretraining task.
-- Rows record only this triple, never weights: equal rows do not mean equal models.
namespace FoundationSurvey

paper_enum Arch := transformerEncoder, transformerDecoder

paper_enum Embed := contextual, autoregressive

paper_enum PretrainTask := lm, mlm, plm

structure PFM where
  arch : Arch
  embed : Embed
  task : PretrainTask
  deriving DecidableEq

-- BERT/RoBERTa/SpanBERT share the MLM encoder row; GPT-2/GPT-3 the LM decoder row.
def bert : PFM := ⟨.transformerEncoder, .contextual, .mlm⟩
def roberta : PFM := bert
def spanbert : PFM := bert
def gpt2 : PFM := ⟨.transformerDecoder, .autoregressive, .lm⟩
def gpt3 : PFM := gpt2
-- XLNet differs from BERT only in the pretraining objective.
def xlnet : PFM := { bert with task := .plm }

table_fact table1_architecture_and_pretraining_contrasts :
    bert = roberta
    ∧ roberta = spanbert
    ∧ gpt2 = gpt3
    ∧ gpt3.task = PretrainTask.lm
    ∧ gpt3.task ≠ bert.task
    ∧ gpt3.embed ≠ bert.embed
    ∧ xlnet.arch = bert.arch
    ∧ xlnet.task = PretrainTask.plm
    ∧ xlnet.task ≠ bert.task

end FoundationSurvey

-- HallucinationTypes.lean
namespace HallucinationTypes

-- P487 物理页4 表1 定义输入冲突、上下文冲突、事实冲突三类幻觉；第一例摘要中输入人名 Hill 被生成成 Lucas。
-- 该实例的冲突对象是任务输入（人名 Hill⇒Lucas），故归为输入冲突，与上下文冲突、事实冲突两类均不同。
paper_enum HallucinationType := inputConflicting, contextConflicting, factConflicting

def summarizationInputName : String := "Hill"
def summarizationGeneratedName : String := "Lucas"

def hillSummaryCaseType : HallucinationType :=
  if summarizationInputName = summarizationGeneratedName
  then HallucinationType.factConflicting
  else HallucinationType.inputConflicting

table_fact hill_summary_case_is_input_conflicting_and_types_differ :
    summarizationInputName ≠ summarizationGeneratedName
    ∧ hillSummaryCaseType = HallucinationType.inputConflicting
    ∧ hillSummaryCaseType ≠ HallucinationType.contextConflicting
    ∧ hillSummaryCaseType ≠ HallucinationType.factConflicting
    ∧ HallucinationType.inputConflicting ≠ HallucinationType.contextConflicting
    ∧ HallucinationType.contextConflicting ≠ HallucinationType.factConflicting

end HallucinationTypes

-- VisualToolchain.lean
namespace VisualToolchain

-- P057 物理页5 表1：Image-to-Edge 与 Edge-to-Image 都在支持列表内，输出类型与下一步输入类型衔接，且两者是不同的 VFM 条目。
-- 图像/边缘图用 Nat 编号建模；常值实现给出反例：类型可组合不等于图像可逆，1 号图像往返后变成 0 号。
paper_enum Artifact := image, edge

def imageToEdgeType : Artifact × Artifact := (Artifact.image, Artifact.edge)
def edgeToImageType : Artifact × Artifact := (Artifact.edge, Artifact.image)

def imageToEdgeConst : Nat → Nat := fun _ => 0
def edgeToImageConst : Nat → Nat := fun _ => 0

table_fact image_edge_chain_composable_but_not_reversible :
    imageToEdgeType.2 = edgeToImageType.1
    ∧ imageToEdgeType.1 = edgeToImageType.2
    ∧ imageToEdgeType ≠ edgeToImageType
    ∧ edgeToImageConst (imageToEdgeConst 1) ≠ 1

end VisualToolchain

-- DecaTasks.lean
namespace DecaTasks

-- P309 物理页3 表1：SQuAD 训练/开发/测试为 87,599 / 10,570 / 9,616 条，指标 nF1；QA-SRL 为 6,414 / 2,183 / 2,201 条，同用 nF1。
-- MWSC 为 80 / 82 / 100 条用 EM，WikiSQL 为 56,355 / 8,421 / 15,878 条用 lfEM；同指标不意味同规模。
paper_enum DecaMetric := nF1, em, lfEM

structure DecaDataset where
  train : Nat
  dev : Nat
  test : Nat
  metric : DecaMetric
  deriving DecidableEq

def squad : DecaDataset := ⟨87599, 10570, 9616, DecaMetric.nF1⟩
def qaSrl : DecaDataset := ⟨6414, 2183, 2201, DecaMetric.nF1⟩
def mwsc : DecaDataset := ⟨80, 82, 100, DecaMetric.em⟩
def wikiSql : DecaDataset := ⟨56355, 8421, 15878, DecaMetric.lfEM⟩

table_fact table1_dataset_sizes_and_metric_assignments :
    squad.metric = DecaMetric.nF1
    ∧ qaSrl.metric = squad.metric
    ∧ qaSrl.train < squad.train
    ∧ mwsc.metric = DecaMetric.em
    ∧ wikiSql.metric = DecaMetric.lfEM
    ∧ mwsc.metric ≠ wikiSql.metric
    ∧ mwsc.train < wikiSql.train

end DecaTasks

-- FactTools.lean
-- FactTool (Chern et al. 2023), Table 2: task → external evidence type.
namespace FactTools

paper_enum FactTask := kbBasedQA, codeGeneration, mathProblems, sciLitReview

paper_enum Evidence := webSearchedResults, pythonLibrary, calculator, googleScholar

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

-- InstructionSurvey.lean
-- Instruction-tuning survey: entity-typing NLI labels for the Trump premise.
-- Both premise-1 branches are kept verbatim so the equation compiler produces
-- exactly the original case split and reduction behaviour.
namespace InstructionSurvey

paper_enum NliLabel := correct, incorrect

paper_enum EntityTypingHypothesis := politician, journalist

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
