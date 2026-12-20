-- p.2 Table 1（FLM-101B 各增长阶段部分配置）：三阶段参数 16B、51B、101B，Tokens 列 245.37B、39.64B、26.54B（十亿 token）。
-- 以 0.01B token 为整数单位（24537/3964/2654）核验单次训练三阶段 token 合计 31155，即 311.55B，与正文“约 3000 亿 token”一致。
namespace ModelGrowth

/-- 16B→51B→101B 增长过程中三阶段续训 token 之和（单位 0.01B token）等于 31155。 -/
theorem growthStagesTokenTotal :
    24537 + 3964 + 2654 = 31155 := by
  decide

end ModelGrowth
