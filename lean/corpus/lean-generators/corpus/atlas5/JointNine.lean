import JointRequired
open Finset LocalCert DualRepair RangeCert WeakSpark Sparse Orders Noisy FibreTest Fused
open scoped RealInnerProductSpace
namespace CompleteEight
noncomputable section
open JointLocal JointLocal.Atom
theorem nineCover : Covers tests := by
  constructor
  · intro r m
    simp only [tests,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact lawOf example1
    · exact lawOf example2
    · exact lawOf example3
    · exact lawOf example4
    · exact lawOf example5
    · exact lawOf example6
    · exact lawOf example7
    · exact lawOf example8
    · exact lawOf example9
  intro s j h
  rw [complete]
  rintro v ⟨u,w,d,t,g,b⟩ sub
  by_contra no
  have reject (r : Test) (m : r ∈ tests) (k : ¬yes r j) (p : ∀ i, v i → yes r i) : False :=
    k (h r m (fun i a => p i (sub i a)))
  clear h sub
  cases j
  · apply reject (input 127) (by decide) (by intro e; change false = true at e; contradiction)
    intro i h
    cases i
    · exact (no h).elim
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  · apply reject (input 63) (by decide) (by intro e; change false = true at e; contradiction)
    intro i h
    cases i
    · exact (no (u h).1).elim
    · exact (no h).elim
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  · apply reject (input 95) (by decide) (by intro e; change false = true at e; contradiction)
    intro i h
    cases i
    · exact (no (u h).2.1).elim
    · rfl
    · exact (no h).elim
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  · apply reject (input 15) (by decide) (by intro e; change false = true at e; contradiction)
    intro i h
    cases i
    · exact (no (d (u h).2.1)).elim
    · exact (no (w h).1).elim
    · exact (no (d h)).elim
    · exact (no h).elim
    · rfl
    · rfl
    · rfl
    · rfl
  · apply reject (input 247) (by decide) (by intro e; change false = true at e; contradiction)
    intro i h
    cases i
    · rfl
    · rfl
    · rfl
    · rfl
    · exact (no h).elim
    · rfl
    · rfl
    · rfl
  · apply reject (input 122) (by decide) (by intro e; change false = true at e; contradiction)
    intro i h
    cases i
    · exact (no (t (u h).2.2).1).elim
    · rfl
    · rfl
    · rfl
    · rfl
    · exact (no h).elim
    · rfl
    · exact (no (t h).1).elim
  · by_cases aa : v .approx
    · apply reject (input 52) (by decide) (by intro e; change false = true at e; contradiction)
      intro i h
      cases i
      · exact (no (w (u h).1).2).elim
      · exact (no (w h).2).elim
      · rfl
      · rfl
      · exact (no (t (g h aa)).2).elim
      · rfl
      · exact (no h).elim
      · exact (no (t h).2).elim
    · apply reject (input 56) (by decide) (by intro e; change false = true at e; contradiction)
      intro i h
      cases i
      · exact (no (w (u h).1).2).elim
      · exact (no (w h).2).elim
      · rfl
      · rfl
      · rfl
      · exact (aa h).elim
      · exact (no h).elim
      · exact (no (t h).2).elim
  · by_cases aa : v .approx
    · apply reject (input 54) (by decide) (by intro e; change false = true at e; contradiction)
      intro i h
      cases i
      · exact (no (u h).2.2).elim
      · exact (no (b h aa)).elim
      · rfl
      · rfl
      · exact (no (g h aa)).elim
      · rfl
      · rfl
      · exact (no h).elim
    · apply reject (input 122) (by decide) (by intro e; change false = true at e; contradiction)
      intro i h
      cases i
      · exact (no (u h).2.2).elim
      · rfl
      · rfl
      · rfl
      · rfl
      · exact (aa h).elim
      · rfl
      · exact (no h).elim

theorem onlyNine {T : Finset Test} (c : Covers T) (n : T.card ≤ 9) : T = tests :=
  (eq_of_subset_of_card_le (required c) (n.trans count.ge)).symm

end
end CompleteEight
