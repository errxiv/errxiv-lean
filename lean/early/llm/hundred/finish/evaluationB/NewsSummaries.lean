namespace NewsSummaries

-- P216 第 6 页 Table 3：多数投票下被判为“最佳摘要”的比例，单位为整数百分点（越高越好）。
-- CNN/DM 风格列 BRIO 36、T0 8、GPT3-D2 58；BBC(XSum) 风格列 BRIO 20、T0 30、GPT3-D2 57。
def cnnBestBrio : Nat := 36
def cnnBestT0 : Nat := 8
def cnnBestGpt3D2 : Nat := 58
def bbcBestBrio : Nat := 20
def bbcBestT0 : Nat := 30
def bbcBestGpt3D2 : Nat := 57

-- 原文称 GPT3-D2 领先次优模型至少 20 个百分点；此处同时确认两数据集的次优模型身份。
theorem gpt3D2LeadsRunnerUpByAtLeastTwentyPoints :
    cnnBestBrio > cnnBestT0 ∧
    bbcBestT0 > bbcBestBrio ∧
    cnnBestGpt3D2 - cnnBestBrio ≥ 20 ∧
    bbcBestGpt3D2 - bbcBestT0 ≥ 20 := by
  decide

end NewsSummaries
