-- Foundation-model survey, Table 1: architecture / embedding / pretraining task.
-- Rows record only this triple, never weights: equal rows do not mean equal models.
namespace FoundationSurvey

inductive Arch | transformerEncoder | transformerDecoder
  deriving DecidableEq

inductive Embed | contextual | autoregressive
  deriving DecidableEq

inductive PretrainTask | lm | mlm | plm
  deriving DecidableEq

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

theorem table1_architecture_and_pretraining_contrasts :
    bert = roberta
    ∧ roberta = spanbert
    ∧ gpt2 = gpt3
    ∧ gpt3.task = PretrainTask.lm
    ∧ gpt3.task ≠ bert.task
    ∧ gpt3.embed ≠ bert.embed
    ∧ xlnet.arch = bert.arch
    ∧ xlnet.task = PretrainTask.plm
    ∧ xlnet.task ≠ bert.task := by
  decide

end FoundationSurvey
