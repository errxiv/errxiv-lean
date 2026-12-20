import EvidenceRecords

/-! # 从候选列表找回一条记录
第 4.6 节在同一疾病子集内按词项重合度排序。只要参与排序的条目来自该子集，
取前 k 项并保留 evidence_id，就仍能指回这个子集中的记录。这个性质与具体打分公式无关。 -/

namespace EvidenceNet

def TopHit (ranked : List Record) (k : Nat) (id : String) : Prop :=
  id ∈ (ranked.take k).map Record.evidenceId

theorem rankedHitHasRecord {records : Set Record} {ranked : List Record}
    (fromSubset : ∀ r ∈ ranked, r ∈ records) {k : Nat} {id : String}
    (hit : TopHit ranked k id) : ∃ r ∈ records, r.evidenceId = id := by
  obtain ⟨r, inTop, key⟩ := List.mem_map.mp hit
  exact ⟨r, fromSubset r (List.mem_of_mem_take inTop), key⟩

/-! ## 对照论文的实测
表 5 三组分别有 7,872、6,622、4,261 条记录填有原文段落及研究情境。
表 7 各抽 50 条，人工判断原文支持的有 47、46、48 条。
下面只核算从原表抄录的数字。 -/
theorem reportedCoverageAndAudit :
    7872 + 6622 + 4261 = 18755 ∧ 47 + 46 + 48 = 141 ∧
    (47 + 46 + 48) * 100 = 94 * (50 + 50 + 50) := by decide

/-- 表 9 的 Top-1、Top-5、Top-10、MRR，单位为千分之一，每组 75 个库内生成的问题。 -/
def reportedLookup : List (Nat × Nat × Nat × Nat) :=
  [(973, 987, 1000, 982), (973, 1000, 1000, 987), (987, 987, 987, 988)]

/-- 按三组 HCC、CRC、SLE 的表列值，每组 Top-5 至少为 0.987。 -/
theorem reportedTopFive :
    reportedLookup.all (fun result => decide (987 ≤ result.2.1)) = true := by decide

end EvidenceNet
