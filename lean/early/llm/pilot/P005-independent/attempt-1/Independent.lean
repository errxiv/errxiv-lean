import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace RabeStaats.AttentionMerge

theorem two_block_weighted_numerator
    (s v : ℕ → ℝ) (A B : Finset ℕ) (hAB : Disjoint A B)
    (m₁ m₂ N₁ N₂ : ℝ)
    (hN₁ : N₁ = Finset.sum A (fun i => v i * Real.exp (s i - m₁)))
    (hN₂ : N₂ = Finset.sum B (fun i => v i * Real.exp (s i - m₂))) :
    N₁ * Real.exp (m₁ - max m₁ m₂) + N₂ * Real.exp (m₂ - max m₁ m₂)
      = Finset.sum (A ∪ B) (fun i => v i * Real.exp (s i - max m₁ m₂)) := by
  -- 逐项恒等式：把以 m 为局部最大值的分子项平移到公共最大值 max m₁ m₂，
  -- 只用 exp_add 与指数上的算术，无需对 max 分情况讨论。
  have hterm : ∀ (i : ℕ) (m : ℝ),
      v i * Real.exp (s i - m) * Real.exp (m - max m₁ m₂)
        = v i * Real.exp (s i - max m₁ m₂) := by
    intro i m
    have hexp : s i - m + (m - max m₁ m₂) = s i - max m₁ m₂ := by ring
    rw [mul_assoc, ← Real.exp_add, hexp]
  -- 拆开不交并，把常数因子乘进两个有限和，再逐项应用 hterm。
  rw [hN₁, hN₂, Finset.sum_union hAB, Finset.sum_mul, Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl (fun i _ => hterm i m₁)
  · exact Finset.sum_congr rfl (fun i _ => hterm i m₂)

end RabeStaats.AttentionMerge
