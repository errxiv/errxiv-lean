import Training
import AttentionScale
import AttentionPosition
import AttentionCounts

/-! # 为什么同一句话可以并行训练？
循环层要沿词序传递状态。注意力的每一行都能直接读取上一层的可见位置。
训练时整句目标已知。要一起计算各行，还要确保每一行看不到自己的答案。
下面把这两件事合在一起。翻译质量和实际训练时间由论文表 2 的实验检验。
-/
namespace Attention.Training

variable {X : Type*} {n h d dv : ℕ}
variable (bos : X) (i t : Fin n) (x y : Fin n → X)
variable (Q K : Fin h → X → Fin d → ℝ) (V : Fin h → X → Fin dv → ℝ)
variable (out : ((Fin h × Fin dv) → ℝ) →ₗ[ℝ] ℝ)

/-- 训练第 j 行时，把目标右移，再读取该位置可见的键和值。 -/
noncomputable abbrev trainingRow (z : Fin n → X) (j : Fin n) : ℝ :=
  let input := shiftRight bos z
  multiHead (rowDependencies j) input (input j) Q K V out

theorem training_argument (visible : i ≤ t) (samePast : ∀ j < t, x j = y j)
    (order : List (Fin n)) (complete : ∀ j, j ∈ order) (initial : Fin n → ℝ) :
    let row := trainingRow bos Q K V out
    i ∈ rowDependencies t ∧
      (∀ k, Chain i.val k t.val → k = t.val - i.val) ∧
      runRows (row x) initial order t = row x t ∧ row x t = row y t := by
  -- 先比较路径：注意力能直接读到 i；递推链需要走 t − i 步。
  obtain ⟨direct, _, chainLength⟩ := one_hop_vs_chain visible
  -- 再固定上一层：各行独立写回，任意完整调度都得到同一结果。
  -- 目标右移配合前缀遮罩，使第 t 行对当前和未来标签的改变保持不变。
  obtain ⟨scheduleAgrees, predictionAgrees⟩ :=
    parallel_shifted_multiHead bos t x y Q K V out initial order complete samePast
  exact ⟨direct, chainLength, scheduleAgrees, predictionAgrees⟩

end Attention.Training
