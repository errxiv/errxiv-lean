import Draft

-- FlashAttention-2 (Dao 2023): 两块在线 softmax 输出的重标定合并。
namespace FlashTwoP007

open P004.OnlineSoftmax

theorem flash2_two_block_output (A B : Finset ℕ) (hdis : Disjoint A B)
    (s v : ℕ → ℝ) (m₁ m₂ m' : ℝ) :
    (weightedExp A s v m₁ * Real.exp (m₁ - m') + weightedExp B s v m₂ * Real.exp (m₂ - m'))
      / (weightedExp A s (fun _ => 1) m₁ * Real.exp (m₁ - m')
          + weightedExp B s (fun _ => 1) m₂ * Real.exp (m₂ - m'))
      = weightedExp (A ∪ B) s v m' / weightedExp (A ∪ B) s (fun _ => 1) m' := by
  rw [weightedExp_merge A B hdis s v m₁ m₂ m',
    weightedExp_merge A B hdis s (fun _ => 1) m₁ m₂ m']

end FlashTwoP007
