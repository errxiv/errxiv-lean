import Mathlib.Tactic.Ring

namespace MetaGradient

-- 论文 p.4 式 (13)：松弛线性注意力下 FeFT(q) = (W_ZSL + ΔW_FT) q，ICL 对应 (W_ZSL + ΔW_ICL) q。
-- 标量简化假设（单头、单维、去掉 X Xᵀ 与投影矩阵结构）：两路输出之差 = 两种更新量之差乘同一查询 q。
theorem icl_ft_output_gap_scalar (wZsl deltaIcl deltaFt q : Int) :
    (wZsl + deltaIcl) * q - (wZsl + deltaFt) * q = (deltaIcl - deltaFt) * q := by
  ring

end MetaGradient
