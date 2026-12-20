namespace AlexaSeq

-- AlexaTM 20B 论文印刷页 3 的表 1 及其表注：encoder 46 层、decoder 32 层、32 个头、d_model=4096，且 d_ff = 4 × d_model。
-- 同一配置的两项核算：d_ff = 16384 通道，每头宽度 d_model/heads = 128 通道。

def modelWidth : Nat := 4096

def attentionHeads : Nat := 32

def feedForwardWidth : Nat := 4 * modelWidth

theorem alexaTm20bFeedForwardAndHeadWidth :
    feedForwardWidth = 16384 ∧ modelWidth / attentionHeads = 128 := by
  decide

end AlexaSeq
