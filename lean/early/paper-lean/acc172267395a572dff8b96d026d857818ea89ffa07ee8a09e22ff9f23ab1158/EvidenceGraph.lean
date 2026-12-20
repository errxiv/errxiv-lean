import EvidenceRecords

/-! # 沿图走若干步，证据节点还能返回记录吗？
第 4.1 节检查两件事：边的两个端点都在节点表内，证据节点编号集与记录编号集相等。
实体节点和证据节点分开，只有后者对应原始证据记录。 -/

namespace EvidenceNet

inductive Node where
  | evidence (id : String)
  | entity (id : String)

structure Graph where
  nodes : Set Node
  edge : Node → Node → Prop

structure GraphChecks (g : Graph) (records : Set Record) : Prop where
  endpoints : ∀ a b, g.edge a b → a ∈ g.nodes ∧ b ∈ g.nodes
  evidenceIds : ∀ id, Node.evidence id ∈ g.nodes ↔ ∃ r ∈ records, r.evidenceId = id

/-- 从已登记的节点出发，可以走零条或更多条有向边。 -/
inductive Walk (g : Graph) (origin : Node) : Node → Prop where
  | start (registered : origin ∈ g.nodes) : Walk g origin origin
  | step {a b} (previous : Walk g origin a) (edge : g.edge a b) : Walk g origin b

theorem walkEndsAtNode {g : Graph} {records : Set Record} (checked : GraphChecks g records)
    {origin n : Node} (walk : Walk g origin n) : n ∈ g.nodes := by
  cases walk with
  | start registered => exact registered
  | step _ edge => exact (checked.endpoints _ _ edge).2

theorem graphHitHasRecord {g : Graph} {records : Set Record} (checked : GraphChecks g records)
    {origin : Node} {id : String} (walk : Walk g origin (.evidence id)) :
    ∃ r ∈ records, r.evidenceId = id :=
  (checked.evidenceIds id).mp (walkEndsAtNode checked walk)

end EvidenceNet
