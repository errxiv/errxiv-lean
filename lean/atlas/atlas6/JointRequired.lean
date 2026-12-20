import JointTests
open Finset LocalCert DualRepair RangeCert WeakSpark Sparse Orders Noisy FibreTest Fused
open scoped RealInnerProductSpace
namespace CompleteEight
noncomputable section
open JointLocal JointLocal.Atom
theorem required {T : Finset Test} (c : Covers T) : tests ⊆ T := by
  simp only [tests,Finset.insert_subset_iff,Finset.singleton_subset_iff]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · refine force c .globalU (lawOf example1) (by intro e; change false = true at e; contradiction) ?_
    rintro v ⟨u,w,d,t,g,b⟩ sub no j h
    cases j
    · exact (no h).elim
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  · refine force c .globalL (lawOf example2) (by intro e; change false = true at e; contradiction) ?_
    rintro v ⟨u,w,d,t,g,b⟩ sub no j h
    cases j
    · exact (no (u h).1).elim
    · exact (no h).elim
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  · refine force c .inject (lawOf example3) (by intro e; change false = true at e; contradiction) ?_
    rintro v ⟨u,w,d,t,g,b⟩ sub no j h
    cases j
    · exact (no (u h).2.1).elim
    · rfl
    · exact (no h).elim
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  · refine force c .shortest (lawOf example4) (by intro e; change false = true at e; contradiction) ?_
    rintro v ⟨u,w,d,t,g,b⟩ sub no j h
    cases j
    · exact (no (d (u h).2.1)).elim
    · exact (no (w h).1).elim
    · exact (no (d h)).elim
    · exact (no h).elim
    · rfl
    · rfl
    · rfl
    · rfl
  · refine force c .gram (lawOf example5) (by intro e; change false = true at e; contradiction) ?_
    rintro v ⟨u,w,d,t,g,b⟩ sub no j h
    cases j
    · rfl
    · rfl
    · rfl
    · rfl
    · exact (no h).elim
    · rfl
    · rfl
    · rfl
  · refine force c .approx (lawOf example6) (by intro e; change false = true at e; contradiction) ?_
    rintro v ⟨u,w,d,t,g,b⟩ sub no j h
    cases j
    · exact (no (t (u h).2.2).1).elim
    · rfl
    · rfl
    · rfl
    · rfl
    · exact (no h).elim
    · rfl
    · exact (no (t h).1).elim
  · refine force c .localL (lawOf example7) (by intro e; change false = true at e; contradiction) ?_
    rintro v ⟨u,w,d,t,g,b⟩ sub no j h
    have gg := sub .gram rfl
    cases j
    · exact (no (w (u h).1).2).elim
    · exact (no (w h).2).elim
    · rfl
    · rfl
    · rfl
    · exact (no (t (g gg h)).2).elim
    · exact (no h).elim
    · exact (no (t h).2).elim
  · refine force c .localL (lawOf example8) (by intro e; change false = true at e; contradiction) ?_
    rintro v ⟨u,w,d,t,g,b⟩ sub no j h
    have aa := sub .approx rfl
    cases j
    · exact (no (w (u h).1).2).elim
    · exact (no (w h).2).elim
    · rfl
    · rfl
    · exact (no (t (g h aa)).2).elim
    · rfl
    · exact (no h).elim
    · exact (no (t h).2).elim
  · refine force c .localU (lawOf example9) (by intro e; change false = true at e; contradiction) ?_
    rintro v ⟨u,w,d,t,g,b⟩ sub no j h
    have aa := sub .approx rfl
    cases j
    · exact (no (u h).2.2).elim
    · exact (no (b h aa)).elim
    · rfl
    · rfl
    · exact (no (g h aa)).elim
    · rfl
    · rfl
    · exact (no h).elim

theorem lowerBound {T : Finset Test} (c : Covers T) : 9 ≤ T.card :=
  count ▸ card_le_card (required c)

end
end CompleteEight
