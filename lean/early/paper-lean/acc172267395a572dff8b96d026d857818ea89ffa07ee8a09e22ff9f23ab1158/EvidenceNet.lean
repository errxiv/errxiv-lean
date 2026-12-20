import EvidenceGraph
import EvidenceLookup

/-! # 无论从图还是从检索入手，怎么找到可核对的原文？
论文把证据记录作为基本单位。图保留记录编号，检索结果也保留编号。
这里重建第 3、4.1、4.6 和 5 节共有的一条论证：在一个已通过一致性检查的发布子集内，
两条路径都指向唯一的记录，读者可以查看文章、段落和情境，再判断这段文字是否支持结论。
实际抽取和检索的质量由论文的人工审查和检索实验衡量，表中数字列在「检索与实测」。 -/

namespace EvidenceNet

/-- 图导航和前 k 项检索都保留证据出处，并能用同一编号返回图中。 -/
theorem traceableEvidence {records : Set Record} {g : Graph}
    (recordQC : RecordChecks records) (graphQC : GraphChecks g records)
    {ranked : List Record} (fromSubset : ∀ r ∈ ranked, r ∈ records)
    {origin : Node} {k : Nat} {id : String}
    (hit : Walk g origin (.evidence id) ∨ TopHit ranked k id) :
    Node.evidence id ∈ g.nodes ∧
    ∃! r, r ∈ records ∧ r.evidenceId = id ∧ r.inspectable := by
  -- 两个入口都先还原出同一个条件：这个编号出现在原始记录中。
  have found : ∃ r ∈ records, r.evidenceId = id := by
    rcases hit with graphHit | rankedHit
    · exact graphHitHasRecord graphQC graphHit
    · exact rankedHitHasRecord fromSubset rankedHit
  -- 编号对齐保证可回到图上。编号唯一、字段填齐保证原文可查。
  exact ⟨(graphQC.evidenceIds id).mpr found, resolveRecord recordQC found⟩

end EvidenceNet
