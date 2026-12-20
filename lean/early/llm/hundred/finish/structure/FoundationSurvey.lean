namespace FoundationSurvey

-- P201 物理页17 表1 只给出架构/嵌入/预训练任务，未给参数量与层数，故此处仅对照这三列。
-- BERT(2018)、RoBERTa(2019)、SpanBERT(2020) 同为 Transformer Encoder + Contextual + MLM；GPT-2/GPT-3 为 Decoder + Autoregressive + LM；XLNet 同为 Encoder 但任务是 PLM。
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

def bert : PFM := ⟨Arch.transformerEncoder, Embed.contextual, PretrainTask.mlm⟩
def roberta : PFM := ⟨Arch.transformerEncoder, Embed.contextual, PretrainTask.mlm⟩
def spanbert : PFM := ⟨Arch.transformerEncoder, Embed.contextual, PretrainTask.mlm⟩
def gpt2 : PFM := ⟨Arch.transformerDecoder, Embed.autoregressive, PretrainTask.lm⟩
def gpt3 : PFM := ⟨Arch.transformerDecoder, Embed.autoregressive, PretrainTask.lm⟩
def xlnet : PFM := ⟨Arch.transformerEncoder, Embed.contextual, PretrainTask.plm⟩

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
