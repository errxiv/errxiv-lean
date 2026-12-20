import Mathlib.Data.Finset.Card

-- p.7 Figure 4 caption：静态偏好数据集按 50:50 切分，两半各训一个 PM（train PM / test PM），RLHF 只对 train PM 优化。
-- 只核验划分设计：总量 2n 条、两半各 n 条且不相交时，任一条比较样本不可能同时落入两个 PM 的训练半集。
namespace HelpfulHarmless

/-- 等量不相交切分下，每半 n 条，且不存在同时属于 train 半与 test 半的样本。 -/
theorem fiftyFiftyPreferenceSplitDisjoint {α : Type*} (n : Nat)
    (trainHalf testHalf : Finset α)
    (hcard : trainHalf.card + testHalf.card = 2 * n)
    (heq : trainHalf.card = testHalf.card)
    (hdisj : Disjoint trainHalf testHalf) :
    trainHalf.card = n ∧ testHalf.card = n ∧
      ¬ ∃ x : α, x ∈ trainHalf ∧ x ∈ testHalf := by
  refine ⟨by omega, by omega, ?_⟩
  rintro ⟨x, hxTrain, hxTest⟩
  exact Finset.disjoint_left.mp hdisj hxTrain hxTest

end HelpfulHarmless
