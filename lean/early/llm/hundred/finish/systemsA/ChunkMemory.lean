namespace ChunkMemory

-- PatrickStar 论文印刷页 9 的表 3：YARD 上 10B 模型选中 chunk size 288M、UTIL 94.47%；18B 模型选中 312M、UTIL 91.5%（单位沿用原文的 M 与百分点）。
-- 利用率以 0.01 个百分点为整数单位：18B 配置的 chunk 更大（288 < 312），而利用率更低（9150 < 9447），仅为两配置的报告值比较，不声称最优性。

def chunkSize10bYard : Nat := 288

def chunkSize18bYard : Nat := 312

def util10bYardInHundredthPercent : Nat := 9447

def util18bYardInHundredthPercent : Nat := 9150

theorem yardChunkSizeAndUtilizationComparison :
    chunkSize10bYard < chunkSize18bYard ∧
      util18bYardInHundredthPercent < util10bYardInHundredthPercent := by
  decide

end ChunkMemory
