namespace Interrogate

-- P083 第 5 页 Table 1：少样本提示下各 F_LLM 的幻觉率，单位整数百分点（越低越好）。
-- Movies 子集 3000 条（IOU<80% 判为幻觉）、Books 子集 3000 条、GCI；同一模型跨数据集比较。
def gpt3HallucinationRates : List Nat := [37, 38, 0]
def llama2SevenBHallucinationRates : List Nat := [87, 66, 25]
def llama2ThirteenBHallucinationRates : List Nat := [72, 58, 60]

-- 幻觉率强烈依赖数据集：GPT3 在 Movies/Books 约 37–38% 而 GCI 为 0%；Llama-2 7B 在 Movies 比 Books 高 21 个百分点。
theorem hallucinationRateVariesAcrossDatasets :
    gpt3HallucinationRates[0]! = 37 ∧
    gpt3HallucinationRates[2]! = 0 ∧
    gpt3HallucinationRates[0]! - gpt3HallucinationRates[2]! ≥ 30 ∧
    llama2SevenBHallucinationRates[0]! - llama2SevenBHallucinationRates[1]! = 21 ∧
    llama2ThirteenBHallucinationRates[0]! < llama2SevenBHallucinationRates[0]! := by
  decide

end Interrogate
