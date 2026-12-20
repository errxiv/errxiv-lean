import JointAlgorithm
open Finset LocalCert DualRepair RangeCert WeakSpark Sparse Orders Noisy FibreTest Fused
open scoped RealInnerProductSpace
namespace CompleteEight
noncomputable section
open JointLocal JointLocal.Atom
def profile {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A : (I → ℝ) →L[ℝ] F) (k : ℕ) (x : I → ℝ) (n : ℕ) : Prop :=
    (supp x).card ≤ k ∧ ∀ i, holds A k x i ↔ yes (input n) i

theorem example1 : profile (M 2 1) 1 y 127 := by
  refine ⟨hy,?_⟩
  intro j
  cases j
  · exact iff_of_false (missGlobal.1) (by intro e; change false = true at e; contradiction)
  · exact iff_of_true (missGlobal.2 _ (by decide)) rfl
  · exact iff_of_true (missGlobal.2 _ (by decide)) rfl
  · exact iff_of_true (missGlobal.2 _ (by decide)) rfl
  · exact iff_of_true (missGlobal.2 _ (by decide)) rfl
  · exact iff_of_true (missGlobal.2 _ (by decide)) rfl
  · exact iff_of_true (missGlobal.2 _ (by decide)) rfl
  · exact iff_of_true (missGlobal.2 _ (by decide)) rfl

theorem example2 : profile (M 3 1) 1 0 63 := by
  refine ⟨(emptySize _),?_⟩
  obtain ⟨u,w,d,v,g,b⟩ := sound (M 3 1) 1 0 (emptySize _)
  have ii := JointLocal.inject 3 1 one_ne_zero (by norm_num)
  have no : ¬ optimal (M 3 1) 1 := by
    rw [JointLocal.weak 3 1 one_ne_zero (by norm_num)];norm_num
  intro j
  cases j
  · exact iff_of_false (fun h => no (u h).1) (by intro e; change false = true at e; contradiction)
  · exact iff_of_false (no) (by intro e; change false = true at e; contradiction)
  · exact iff_of_true (ii) rfl
  · exact iff_of_true (d ii) rfl
  · exact iff_of_true (easy _ _ (by simp)) rfl
  · exact iff_of_true (easy _ _ (by simp)) rfl
  · exact iff_of_true (easy _ _ (by simp)) rfl
  · exact iff_of_true (easy _ _ (by simp)) rfl

theorem example3 : profile (LocalCases.L 1 1) 1 0 95 := by
  refine ⟨(emptySize _),?_⟩
  obtain ⟨u,w,d,v,g,b⟩ := sound (LocalCases.L 1 1) 1 0 (emptySize _)
  intro j
  cases j
  · exact iff_of_false (fun h => collide (u h).2.1) (by intro e; change false = true at e; contradiction)
  · exact iff_of_true (equalCols) rfl
  · exact iff_of_false (collide) (by intro e; change false = true at e; contradiction)
  · exact iff_of_true ((w equalCols).1) rfl
  · exact iff_of_true (easy _ _ (by simp)) rfl
  · exact iff_of_true (easy _ _ (by simp)) rfl
  · exact iff_of_true (easy _ _ (by simp)) rfl
  · exact iff_of_true (easy _ _ (by simp)) rfl

theorem example4 : profile (LocalCases.L 0 0) 1 0 15 := by
  refine ⟨(emptySize _),?_⟩
  obtain ⟨u,w,d,v,g,b⟩ := sound (LocalCases.L 0 0) 1 0 (emptySize _)
  intro j
  cases j
  · exact iff_of_false (fun h => vanish (d (u h).2.1)) (by intro e; change false = true at e; contradiction)
  · exact iff_of_false (fun h => vanish (w h).1) (by intro e; change false = true at e; contradiction)
  · exact iff_of_false (fun h => vanish (d h)) (by intro e; change false = true at e; contradiction)
  · exact iff_of_false (vanish) (by intro e; change false = true at e; contradiction)
  · exact iff_of_true (easy _ _ (by simp)) rfl
  · exact iff_of_true (easy _ _ (by simp)) rfl
  · exact iff_of_true (easy _ _ (by simp)) rfl
  · exact iff_of_true (easy _ _ (by simp)) rfl

theorem example5 : profile (M 1 2) 1 y 247 := by
  refine ⟨hy,?_⟩
  intro j
  cases j
  · exact iff_of_true (missGram.2 _ (by decide)) rfl
  · exact iff_of_true (missGram.2 _ (by decide)) rfl
  · exact iff_of_true (missGram.2 _ (by decide)) rfl
  · exact iff_of_true (missGram.2 _ (by decide)) rfl
  · exact iff_of_false (missGram.1) (by intro e; change false = true at e; contradiction)
  · exact iff_of_true (missGram.2 _ (by decide)) rfl
  · exact iff_of_true (missGram.2 _ (by decide)) rfl
  · exact iff_of_true (missGram.2 _ (by decide)) rfl

theorem example6 : profile (Short.B 2) 1 Short.x 122 := by
  refine ⟨Short.small,?_⟩
  obtain ⟨u,w,d,v,g,b⟩ := sound (Short.B 2) 1 Short.x Short.small
  have ii := Short.inj 2 (by norm_num)
  intro j
  cases j
  · exact iff_of_false (fun h => Short.fails (u h).2.2) (by intro e; change false = true at e; contradiction)
  · exact iff_of_true (Short.allweak) rfl
  · exact iff_of_true (ii) rfl
  · exact iff_of_true (d ii) rfl
  · exact iff_of_true (Short.gram 2 (by norm_num) (by norm_num)) rfl
  · exact iff_of_false (fun h => Short.fails (b Short.allweak h)) (by intro e; change false = true at e; contradiction)
  · exact iff_of_true ((w Short.allweak).2) rfl
  · exact iff_of_false (Short.fails) (by intro e; change false = true at e; contradiction)

theorem example7 : profile (Short.B 3) 1 Short.x 56 := by
  refine ⟨Short.small,?_⟩
  obtain ⟨u,w,d,v,g,b⟩ := sound (Short.B 3) 1 Short.x Short.small
  have ii := Short.inj 3 (by norm_num)
  have gg := Short.gram 3 (by norm_num) (by norm_num)
  intro j
  cases j
  · exact iff_of_false (fun h => Short.lost (w (u h).1).2) (by intro e; change false = true at e; contradiction)
  · exact iff_of_false (fun h => Short.lost (w h).2) (by intro e; change false = true at e; contradiction)
  · exact iff_of_true (ii) rfl
  · exact iff_of_true (d ii) rfl
  · exact iff_of_true (gg) rfl
  · exact iff_of_false (fun h => Short.lost (v (g gg h)).2) (by intro e; change false = true at e; contradiction)
  · exact iff_of_false (Short.lost) (by intro e; change false = true at e; contradiction)
  · exact iff_of_false (fun h => Short.lost (v h).2) (by intro e; change false = true at e; contradiction)

theorem example8 : profile Long.B 2 Long.x 52 := by
  refine ⟨Long.small,?_⟩
  obtain ⟨u,w,d,v,g,b⟩ := sound Long.B 2 Long.x Long.small
  intro j
  cases j
  · exact iff_of_false (fun h => Long.lost (w (u h).1).2) (by intro e; change false = true at e; contradiction)
  · exact iff_of_false (fun h => Long.lost (w h).2) (by intro e; change false = true at e; contradiction)
  · exact iff_of_true (Long.injective) rfl
  · exact iff_of_true (d Long.injective) rfl
  · exact iff_of_false (fun h => Long.lost (v (g h Long.approx)).2) (by intro e; change false = true at e; contradiction)
  · exact iff_of_true (Long.approx) rfl
  · exact iff_of_false (Long.lost) (by intro e; change false = true at e; contradiction)
  · exact iff_of_false (fun h => Long.lost (v h).2) (by intro e; change false = true at e; contradiction)

theorem example9 : profile Tie.B 2 Tie.x 54 := by
  refine ⟨Tie.small,?_⟩
  obtain ⟨u,w,d,v,g,b⟩ := sound Tie.B 2 Tie.x Tie.small
  intro j
  cases j
  · exact iff_of_false (fun h => Tie.tied (u h).2.2) (by intro e; change false = true at e; contradiction)
  · exact iff_of_false (fun h => Tie.tied (b h Tie.approx)) (by intro e; change false = true at e; contradiction)
  · exact iff_of_true (Tie.injective) rfl
  · exact iff_of_true (d Tie.injective) rfl
  · exact iff_of_false (fun h => Tie.tied (g h Tie.approx)) (by intro e; change false = true at e; contradiction)
  · exact iff_of_true (Tie.approx) rfl
  · exact iff_of_true (Tie.least) rfl
  · exact iff_of_false (Tie.tied) (by intro e; change false = true at e; contradiction)

end
end CompleteEight
