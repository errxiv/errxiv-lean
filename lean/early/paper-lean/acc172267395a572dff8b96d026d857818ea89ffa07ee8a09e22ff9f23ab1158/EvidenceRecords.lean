import Mathlib.Data.Set.Basic

/-! # 哪些字段让一条记录可以回查？
按第 2.4 节和表 4，保留记录编号、文章出处、支持段落和研究情境。
同一疾病子集、同一发布版本内比较编号。这里的字段表示简化后的文本。 -/

namespace EvidenceNet

structure Record where
  evidenceId : String
  article : String
  passage : String
  context : String

/-- 回查所需的三个字段均有内容。原文是否确实支持抽取结果需另作人工判断。 -/
def Record.inspectable (r : Record) : Prop :=
  r.article ≠ "" ∧ r.passage ≠ "" ∧ r.context ≠ ""

/-- 将编号唯一和字段填齐作为两个可分别检查的前提。 -/
structure RecordChecks (records : Set Record) : Prop where
  uniqueId : ∀ r ∈ records, ∀ s ∈ records, r.evidenceId = s.evidenceId → r = s
  fields : ∀ r ∈ records, r.inspectable

/-- 第 3 节的回查操作：拿到一个库中编号，就能唯一确定有出处的记录。 -/
theorem resolveRecord {records : Set Record} (checked : RecordChecks records)
    {id : String} (found : ∃ r ∈ records, r.evidenceId = id) :
    ∃! r, r ∈ records ∧ r.evidenceId = id ∧ r.inspectable := by
  obtain ⟨r, member, key⟩ := found
  refine ⟨r, ⟨member, key, checked.fields r member⟩, ?_⟩
  intro s hs
  exact checked.uniqueId s hs.1 r member (hs.2.1.trans key.symm)

end EvidenceNet
