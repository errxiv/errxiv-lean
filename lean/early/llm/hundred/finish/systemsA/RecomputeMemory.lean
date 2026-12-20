import Mathlib.Tactic.Ring

namespace RecomputeMemory

-- 重计算论文印刷页 4 第 4.1 节：每层 attention 激活为 11*s*b*h + 5*a*s^2*b 字节（fp16 每元素 2 字节，dropout mask 每元素 1 字节）。
-- 序列长度 s 翻倍时，关于 s 的线性项系数变 2 倍、二次项系数变 4 倍，此式为纯代数恒等式，维度取 0 时亦成立。

def attentionActivationBytes (s b h a : Nat) : Nat :=
  11 * s * b * h + 5 * a * s * s * b

theorem doublingSequenceLengthScalesLinearAndQuadraticTerms (s b h a : Nat) :
    attentionActivationBytes (2 * s) b h a =
      2 * (11 * s * b * h) + 4 * (5 * a * s * s * b) := by
  unfold attentionActivationBytes
  ring

end RecomputeMemory
