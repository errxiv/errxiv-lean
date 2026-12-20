namespace RecurrentWriter

-- P372 第 6 页 Table 1：20 部不同体裁小说的成对人类比较，且原文声明不同比较组之间的结果不可互比。
-- 取 ~6000 词 Sci-fi 的 Coherent 维度（越高越好），按千分比记为 Nat：对 RE3 组 65.7 vs 28.5，对 DOC 组 59.3 vs 38.1。
def coherentVsRe3Ours : Nat := 657
def coherentVsRe3Baseline : Nat := 285
def coherentVsDocOurs : Nat := 593
def coherentVsDocBaseline : Nat := 381

-- 只在各基线自己那一组内核对：RecurrentGPT 在两组比较中均获胜，组内胜率差分别为 37.2 与 21.2 个百分点。
theorem recurrentGptWinsCoherenceWithinEachComparison :
    coherentVsRe3Ours > coherentVsRe3Baseline ∧
    coherentVsRe3Ours - coherentVsRe3Baseline = 372 ∧
    coherentVsDocOurs > coherentVsDocBaseline ∧
    coherentVsDocOurs - coherentVsDocBaseline = 212 := by
  decide

end RecurrentWriter
