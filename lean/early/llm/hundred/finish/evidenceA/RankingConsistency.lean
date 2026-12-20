namespace RankingConsistency

-- 物理页 P402（正文 p.3）Table 2：同一 Overall 行、同一 Top-1 consistency rate 列（比率 0–1），one-by-one 0.6836、one-for-all 0.3483。
-- 以 0.0001 为整数单位差 3353（0.3353）；同一 Overall 行的 Spearman 列 0.5321 对 0.5006 差 315（0.0315），两列不混用。
theorem oneByOneMinusOneForAllOnOverallRow :
    (6836 : Int) - 3483 = 3353 ∧ (5321 : Int) - 5006 = 315 := by
  decide

end RankingConsistency
