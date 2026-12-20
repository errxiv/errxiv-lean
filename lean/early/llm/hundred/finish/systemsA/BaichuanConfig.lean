namespace BaichuanConfig

-- Baichuan 2 论文印刷页 4 的表 3：7B 为 hidden 4096 / FFN 11008 / 32 头 / 32 层，13B 为 hidden 5120 / FFN 13696 / 40 头 / 40 层。
-- 只核验表内可读关系：两模型头数等于层数，每头维度 hidden/heads = 128 通道，FFN 宽度是 128 的整数倍（11008=86*128，13696=107*128）。

def hiddenSize7b : Nat := 4096

def numHeads7b : Nat := 32

def numLayers7b : Nat := 32

def ffnSize7b : Nat := 11008

def hiddenSize13b : Nat := 5120

def numHeads13b : Nat := 40

def numLayers13b : Nat := 40

def ffnSize13b : Nat := 13696

theorem baichuan2WidthHeadAndLayerRelations :
    numHeads7b = numLayers7b ∧ numHeads13b = numLayers13b ∧
      hiddenSize7b / numHeads7b = 128 ∧ hiddenSize13b / numHeads13b = 128 ∧
      ffnSize7b % 128 = 0 ∧ ffnSize13b % 128 = 0 := by
  decide

end BaichuanConfig
