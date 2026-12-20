import JointLaw
open Finset LocalCert DualRepair RangeCert WeakSpark Sparse Orders Noisy FibreTest Fused
open scoped RealInnerProductSpace
namespace CompleteEight
noncomputable section
open JointLocal
open JointLocal.Atom
theorem complete (s : Atom → Prop) (j : Atom) :
    follows s j ↔ ∀ v : Atom → Prop, Law v → (∀ i, s i → v i) → v j := by
  constructor
  · intro h v l sub
    have r : follows v j := fun I F _ _ _ _ A k x t b => h I F A k x t
      (fun i z => b i (sub i z))
    obtain ⟨u,w,d,t,g,b⟩ := l
    clear h sub
    by_contra no
    cases j with
    | globalU =>
      apply missGlobal.1 (r _ _ (M 2 1) 1 y hy ?_)
      intro i h
      exact missGlobal.2 i (fun e => no (e ▸ h))
    | globalL =>
      apply (show ¬optimal (M 3 1) 1 by
        rw [JointLocal.weak 3 1 one_ne_zero (by norm_num)];norm_num)
        (r _ _ (M 3 1) 1 0 (emptySize _) ?_)
      have i := JointLocal.inject 3 1 one_ne_zero (by norm_num)
      intro j h
      cases j
      · exact (no (u h).1).elim
      · exact (no h).elim
      · exact i
      · exact WeakSpark.strong _ _ i
      all_goals exact easy _ _ (by simp)
    | inject =>
      apply collide (r _ _ (LocalCases.L 1 1) 1 0 (emptySize _) ?_)
      intro i h
      cases i
      · exact (no (u h).2.1).elim
      · exact equalCols
      · exact (no h).elim
      · exact WeakSpark.minimal _ _ equalCols
      all_goals exact easy _ _ (by simp)
    | shortest =>
      apply vanish (r _ _ (LocalCases.L 0 0) 1 0 (emptySize _) ?_)
      intro i h
      cases i
      · exact (no (d (u h).2.1)).elim
      · exact (no (w h).1).elim
      · exact (no (d h)).elim
      · exact (no h).elim
      all_goals exact easy _ _ (by simp)
    | gram =>
      apply missGram.1 (r _ _ (M 1 2) 1 y hy ?_)
      intro i h
      exact missGram.2 i (fun e => no (e ▸ h))
    | approx =>
      have noA : ¬v .approx := no
      have noU : ¬v .localU := fun h => no (t h).1
      apply Short.fails (bridge _ _ _ Short.small Short.allweak (r _ _ (Short.B 2) 1 Short.x Short.small ?_))
      have l := Short.allweak
      intro i h
      cases i
      · exact (noU (u h).2.2).elim
      · exact l
      · exact Short.inj 2 (by norm_num)
      · exact WeakSpark.minimal _ _ l
      · exact Short.gram 2 (by norm_num) (by norm_num)
      · exact (noA h).elim
      · exact (allLeast _ _).mp l Short.x Short.small
      · exact (noU h).elim
    | localL =>
      have noU : ¬v .localU := fun h => no (t h).2
      have noW : ¬v .globalL := fun h => no (w h).2
      by_cases a : v .approx
      · apply Long.lost (r _ _ Long.B 2 Long.x Long.small ?_)
        intro i h
        cases i
        · exact (noW (u h).1).elim
        · exact (noW h).elim
        · exact Long.injective
        · exact WeakSpark.strong _ _ Long.injective
        · exact (noU (g h a)).elim
        · exact Long.approx
        · exact (no h).elim
        · exact (noU h).elim
      · apply Short.lost (r _ _ (Short.B 3) 1 Short.x Short.small ?_)
        have j := Short.inj 3 (by norm_num)
        intro i h
        cases i
        · exact (noW (u h).1).elim
        · exact (noW h).elim
        · exact j
        · exact WeakSpark.strong _ _ j
        · exact Short.gram 3 (by norm_num) (by norm_num)
        · exact (a h).elim
        · exact (no h).elim
        · exact (noU h).elim
    | localU =>
      by_cases a : v .approx
      · apply Tie.tied (r _ _ Tie.B 2 Tie.x Tie.small ?_)
        intro i h
        cases i
        · exact (no (u h).2.2).elim
        · exact (no (b h a)).elim
        · exact Tie.injective
        · exact WeakSpark.strong _ _ Tie.injective
        · exact (no (g h a)).elim
        · exact Tie.approx
        · exact Tie.least
        · exact (no h).elim
      have noU : ¬v .localU := no
      have noA : ¬v .approx := a
      apply Short.fails (r _ _ (Short.B 2) 1 Short.x Short.small ?_)
      have l := Short.allweak
      intro i h
      cases i
      · exact (noU (u h).2.2).elim
      · exact l
      · exact Short.inj 2 (by norm_num)
      · exact WeakSpark.minimal _ _ l
      · exact Short.gram 2 (by norm_num) (by norm_num)
      · exact (noA h).elim
      · exact (allLeast _ _).mp l Short.x Short.small
      · exact (noU h).elim
  · intro h I F _ _ _ _ A k x t
    exact h _ (sound A k x t)
end
end CompleteEight
