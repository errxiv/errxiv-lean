import TwoSides
open Set
namespace PaperLab.Meta
variable {α : Type} [Nonempty α] (C : Set (Set α)) (x N : Set α)
def successors := {y | nextState C x y}

theorem selectStep (meet : closed C) (s : separates C x N) :
    ∃ f : Set α → α, Set.InjOn f (successors C x) ∧ ∀ y ∈ successors C x, f y ∈ (y \ x) ∩ N := by
  classical
  · have h : Nonempty α := inferInstance
    have ex (y : Set α) : ∃ i, y ∈ successors C x → i ∈ (y \ x) ∩ N := by
      by_cases ok : y ∈ successors C x
      · obtain ⟨i,a,b⟩ := visit C x N s y ok
        exact ⟨i,fun _ => ⟨a,b⟩⟩
      exact ⟨Classical.choice h,fun m => (ok m).elim⟩
    choose f t using ex
    refine ⟨f,?_,t⟩
    intro y hy z hz eq
    by_contra ne
    exact Set.disjoint_left.mp (disjointSteps C x meet hy hz ne)
      (t y hy).1 (eq.symm ▸ (t z hz).1)


theorem bound (meet : closed C) (s : separates C x N) (finite : N.Finite) :
    (successors C x).ncard ≤ N.ncard := by
  obtain ⟨f,i,t⟩ := selectStep C x N meet s
  exact Set.ncard_le_ncard_of_injOn f (fun y hy => (t y hy).2) i finite

theorem sharp (meet : closed C) (fin : C.Finite) :
    ∃ N, separates C x N ∧ N.Finite ∧ N.ncard = (successors C x).ncard := by
  have ok : separates C x xᶜ := by
    refine ⟨disjoint_compl_right,fun y _ sub d => subset_antisymm ?_ sub⟩
    intro i hi
    by_contra ne
    exact Set.disjoint_left.mp d hi ne
  obtain ⟨f,i,t⟩ := selectStep C x xᶜ meet ok
  have small : (successors C x).Finite := fin.subset fun _ h => h.1
  refine ⟨f '' successors C x,?_,small.image f,Set.ncard_image_of_injOn i⟩
  rw [hits C x _ fin]
  constructor
  · rw [Set.disjoint_left]
    rintro _ hx ⟨y,hy,rfl⟩
    exact (t y hy).1.2 hx
  · exact fun y hy => ⟨f y,(t y hy).1,y,hy,rfl⟩

theorem minimum (meet : closed C) (fin : C.Finite) (k : ℕ) :
    (∃ N, separates C x N ∧ N.Finite ∧ N.ncard ≤ k) ↔ (successors C x).ncard ≤ k := by
  constructor
  · rintro ⟨N,s,f,h⟩
    exact (bound C x N meet s f).trans h
  · intro le
    obtain ⟨N,s,f,e⟩ := sharp C x meet fin
    exact ⟨N,s,f,e.le.trans le⟩

end PaperLab.Meta
