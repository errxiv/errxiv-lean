namespace DecaTasks

-- P309 物理页3 表1：SQuAD 训练/开发/测试为 87,599 / 10,570 / 9,616 条，指标 nF1；QA-SRL 为 6,414 / 2,183 / 2,201 条，同用 nF1。
-- MWSC 为 80 / 82 / 100 条用 EM，WikiSQL 为 56,355 / 8,421 / 15,878 条用 lfEM；同指标不意味同规模。
inductive DecaMetric | nF1 | em | lfEM
  deriving DecidableEq

structure DecaDataset where
  train : Nat
  dev : Nat
  test : Nat
  metric : DecaMetric
  deriving DecidableEq

def squad : DecaDataset := ⟨87599, 10570, 9616, DecaMetric.nF1⟩
def qaSrl : DecaDataset := ⟨6414, 2183, 2201, DecaMetric.nF1⟩
def mwsc : DecaDataset := ⟨80, 82, 100, DecaMetric.em⟩
def wikiSql : DecaDataset := ⟨56355, 8421, 15878, DecaMetric.lfEM⟩

theorem table1_dataset_sizes_and_metric_assignments :
    squad.metric = DecaMetric.nF1
    ∧ qaSrl.metric = squad.metric
    ∧ qaSrl.train < squad.train
    ∧ mwsc.metric = DecaMetric.em
    ∧ wikiSql.metric = DecaMetric.lfEM
    ∧ mwsc.metric ≠ wikiSql.metric
    ∧ mwsc.train < wikiSql.train := by
  decide

end DecaTasks
