-- p.7 Table 3（LongBench，同一评测条件）Total 列：InternLM2-7B 基线 45.43，加 LongWanjuan 后 50.26；LLaMA2-7B 加 LongWanjuan 为 33.10。
-- 分数放大 100 倍记为 0.01 分；核验提议配方对 InternLM2-7B 的 Total 增益为 483（4.83 分），且高于 LongChat-v1.5-7B-32K 的 33.22。
namespace LongTextData

/-- LongBench Total 列：提议数据配方的绝对增益（0.01 分）与相对基线的严格提升。 -/
theorem longWanjuanImprovesInternLM2Total :
    5026 - 4543 = 483 ∧ 4543 < 5026 ∧ 3322 < 5026 := by
  decide

end LongTextData
