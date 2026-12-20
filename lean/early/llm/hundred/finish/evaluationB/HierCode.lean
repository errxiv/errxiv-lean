namespace HierCode

-- P314 第 5 页 Table I：RoboCodeGen（37 道函数生成题）单元测试通过率，单位整数百分点。
-- GPT-3 6.7B: Flat 3 / Hier 5；GPT-3 175B: 68 / 84；Codex cushman: 54 / 57；Codex davinci: 81 / 95。
def flatPass : List Nat := [3, 68, 54, 81]
def hierarchicalPass : List Nat := [5, 84, 57, 95]

-- 原文“Hierarchical performs better across the board”：逐模型严格更高，提升为 2、16、3、14 共 35 个百分点。
-- 均值 8.75 个百分点用四倍等式表述（875 为百分之一百分点单位），避免 Nat 除法截断。
theorem hierarchicalBeatsFlatOnEveryModel :
    (List.zip flatPass hierarchicalPass).all (fun p => p.1 < p.2) = true ∧
    hierarchicalPass.sum - flatPass.sum = 35 ∧
    (hierarchicalPass.sum - flatPass.sum) * 100 = 4 * 875 := by
  decide

end HierCode
