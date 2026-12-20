namespace CascadeDecision

-- 论文 p.3 §2.2：decision maker 只在弱模型答案一致性不足时才升级调用强模型；式 (2) 的 s 为一致率。
-- 抽象：requests 为请求数，escalated 为被升级数，cost 单位为“每请求每模型的抽象调用价”；总成本 = 弱模型全调 + 强模型仅升级部分。
def cascadeCost (requests escalated weakCost strongCost : Nat) : Nat :=
  requests * weakCost + escalated * strongCost

theorem cascade_extra_calls_and_cost
    (requests escalated weakCost strongCost : Nat) (hEsc : escalated ≤ requests) :
    cascadeCost requests escalated weakCost strongCost
      = requests * (weakCost + strongCost) - (requests - escalated) * strongCost := by
  have hsplit : (requests - escalated) * strongCost + escalated * strongCost
      = requests * strongCost := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hEsc]
  unfold cascadeCost
  rw [Nat.mul_add]
  omega

end CascadeDecision
