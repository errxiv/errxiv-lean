import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace SafePreference

-- 论文 p.3 §2 Safe RL：CMDP 的约束集 C = {(c_i, b_i)}，可行策略集 Π_C = ∩_i {π | J^{c_i}(π) ≤ b_i}。
-- 保留期望折扣代价语义：把 J^{c_i} 抽象为策略上的实值函数；预算逐约束收紧后可行集单调收缩（包含关系）。
def feasiblePolicies (numConstraints : Nat) (costReturn : Nat → Policy → ℝ)
    (budget : Nat → ℝ) (P : Policy) : Prop :=
  ∀ i, i < numConstraints → costReturn i P ≤ budget i

theorem tighter_budgets_shrink_feasible_set
    (numConstraints : Nat) (costReturn : Nat → Policy → ℝ)
    (tightBudget looseBudget : Nat → ℝ)
    (hTight : ∀ i, i < numConstraints → tightBudget i ≤ looseBudget i) :
    ∀ P : Policy, feasiblePolicies numConstraints costReturn tightBudget P →
      feasiblePolicies numConstraints costReturn looseBudget P := by
  intro P hP i hi
  have h1 : costReturn i P ≤ tightBudget i := hP i hi
  have h2 : tightBudget i ≤ looseBudget i := hTight i hi
  linarith

end SafePreference
