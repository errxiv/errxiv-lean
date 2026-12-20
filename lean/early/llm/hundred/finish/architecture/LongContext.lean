-- p.4 Table 1（标准短上下文基准）Math 列：70B 的 Llama2 为 35.2、Llama2-Long 为 41.3（百分比，统一放大 10 倍记为 0.1 个百分点）。
-- 只核验短上下文 Math 列的两种上下文配置差 61（即 6.1 个百分点），不据此断言长上下文性能。
namespace LongContext

/-- 短上下文 Math 列：Llama2-Long-70B 减 Llama2-70B 的得分差（单位 0.1 个百分点）。 -/
theorem llama2Long70bMathExceedsLlama2Math :
    413 - 352 = 61 ∧ 352 < 413 := by
  decide

end LongContext
