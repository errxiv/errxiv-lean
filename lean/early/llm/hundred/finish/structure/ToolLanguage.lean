namespace ToolLanguage

-- P338 物理页3：TALM 自博弈每例最多生成 N=600 条工具使用序列，评测时改用 4 束 beam 解码只输出 1 条。
-- 计数单位为“条/例”，保留集是生成候选集的子集，故其规模不超过生成数，也不超过原文上限 600。
def talmCandidateCapPerExample : Nat := 600

theorem talm_retained_within_candidate_cap
    (generated retained : Nat)
    (hCap : generated ≤ talmCandidateCapPerExample)
    (hFilter : retained ≤ generated) :
    retained ≤ 600 := by
  have hChain : retained ≤ talmCandidateCapPerExample := Nat.le_trans hFilter hCap
  exact hChain

end ToolLanguage
