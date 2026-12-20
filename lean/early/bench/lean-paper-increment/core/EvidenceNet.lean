import Mathlib.Data.Set.Basic

-- EvidenceRecords.lean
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



-- EvidenceGraph.lean
/-! # 沿图走若干步，证据节点还能返回记录吗？
第 4.1 节检查两件事：边的两个端点都在节点表内，证据节点编号集与记录编号集相等。
实体节点和证据节点分开，只有后者对应原始证据记录。 -/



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



-- EvidenceLookup.lean
/-! # 从候选列表找回一条记录
第 4.6 节在同一疾病子集内按词项重合度排序。只要参与排序的条目来自该子集，
取前 k 项并保留 evidence_id，就仍能指回这个子集中的记录。这个性质与具体打分公式无关。 -/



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

-- EvidenceNet.lean
/-! # 无论从图还是从检索入手，怎么找到可核对的原文？
论文把证据记录作为基本单位。图保留记录编号，检索结果也保留编号。
这里重建第 3、4.1、4.6 和 5 节共有的一条论证：在一个已通过一致性检查的发布子集内，
两条路径都指向唯一的记录，读者可以查看文章、段落和情境，再判断这段文字是否支持结论。
实际抽取和检索的质量由论文的人工审查和检索实验衡量，表中数字列在「检索与实测」。 -/


/-- 图导航和前 k 项检索都保留证据出处，并能用同一编号返回图中。 -/
theorem EvidenceNet.traceableEvidence {records : Set Record} {g : Graph}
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


