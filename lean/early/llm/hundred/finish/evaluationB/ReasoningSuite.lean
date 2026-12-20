namespace ReasoningSuite

-- P276 第 18 页 Table 1：o1-preview 评测所用 NLI 数据集规模，单位为千条样本（433k 记为 433）。
-- MNLI 433k、ANLI 169k、QNLI 115k、MedNLI 14k、RadQNLI 10k；表未给具体训练/验证划分，故只断言规模关系。
def mnliSizeK : Nat := 433
def anliSizeK : Nat := 169
def qnliSizeK : Nat := 115
def medNliSizeK : Nat := 14
def radQnliSizeK : Nat := 10

-- MNLI 规模最大且超过其余四个之和；两个医学域数据集（MedNLI、RadQNLI）合计仅 24k，不足 QNLI 的四分之一。
theorem mnliDominatesTheNliSuite :
    mnliSizeK > anliSizeK + qnliSizeK + medNliSizeK + radQnliSizeK ∧
    anliSizeK > qnliSizeK ∧
    medNliSizeK + radQnliSizeK = 24 ∧
    (medNliSizeK + radQnliSizeK) * 4 < qnliSizeK := by
  decide

end ReasoningSuite
