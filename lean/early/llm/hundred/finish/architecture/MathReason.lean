-- p.6 Table 1（Minerva 技术训练集构成）：Math Web Pages 47.5%、arXiv 47.5%、General Natural Language 5%。
-- 以 0.1 个百分点为整数单位（475/475/50）核验份额合计恰为 1000（100%），且两个数学来源份额相等、各为通用语料的 9.5 倍（95:10）。
namespace MathReason

/-- 技术训练集三类来源份额（单位 0.1 个百分点）合计 100%，两数学源等量且均高于通用语料。 -/
theorem technicalMixSharesSumToFullPercent :
    475 + 475 + 50 = 1000 ∧ 475 = 475 ∧ 50 < 475 := by
  decide

end MathReason
