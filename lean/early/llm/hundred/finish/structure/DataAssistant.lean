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
  unfold summarizerInput
  rw [hHist, hUtt, hResp]

end DataAssistant
