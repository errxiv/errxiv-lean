import TwoSides
namespace PaperLab.Meta
open Set
variable {α : Type} (C L T : Set (Set α))

/-- A clause has an arbitrary set of conjunctive premises and a nonempty
    disjunctive head. Failure is exactly matchesFacts P H. -/
def clause (P H y : Set α) := ¬matchesFacts P H y

/-- Tests that preserve agreement of every pair of clauses, including on
    rows where one or both premise sets are absent. -/
def compares := T ⊆ C ∧ ∀ P H, H ∈ L → ∀ Q K, K ∈ L →
    (∀ y ∈ T, clause P H y ↔ clause Q K y) →
    ∀ y ∈ C, clause P H y ↔ clause Q K y

def plusOne := {F : Set α | ∃ H ∈ L, ∃ j, F = insert j H}

theorem extract (compare : compares C L T) : bank C (plusOne L) T := by
  refine ⟨compare.1,?_⟩
  rintro P _ ⟨H,h,j,rfl⟩ ⟨y,cy,py,d⟩
  have off := Set.disjoint_left.mp d
  have no : j ∉ y := fun t => off t (mem_insert _ _)
  have d' : Disjoint y H := d.mono_right (subset_insert _ _)
  by_contra none
  have onT : ∀ z ∈ T, clause P H z ↔ clause (insert j P) H z := by
    intro z tz
    constructor
    · exact fun a b => a ⟨(subset_insert _ _).trans b.1,b.2⟩
    · intro a b
      by_cases u : j ∈ z
      · exact a ⟨insert_subset u b.1,b.2⟩
      apply none
      refine ⟨z,tz,b.1,Set.disjoint_left.mpr ?_⟩
      intro i iz ih
      rcases mem_insert_iff.mp ih with rfl|k
      · exact u iz
      exact Set.disjoint_left.mp b.2 iz k
  have first := compare.2 P H h (insert j P) H h onT y cy
  exact first.mpr (fun ok => no (ok.1 (mem_insert _ _))) ⟨py,d'⟩

theorem detect (valid : ∀ H ∈ L, H.Nonempty) (b : bank C (plusOne L) T)
    {P H Q K y : Set α} (h : H ∈ L) (cy : y ∈ C)
    (f : matchesFacts P H y) (g : clause Q K y) :
    ∃ z ∈ T, matchesFacts P H z ∧ clause Q K z := by
  by_cases q : Q ⊆ y
  · obtain ⟨j,jh⟩ := valid H h
    have k : ¬ Disjoint y K := fun d => g ⟨q,d⟩
    have hh : H ∈ plusOne L := ⟨H,h,j,(insert_eq_of_mem jh).symm⟩
    obtain ⟨z,tz,yz,d⟩ := b.2 y H hh ⟨y,cy,Subset.rfl,f.2⟩
    exact ⟨z,tz,⟨f.1.trans yz,d⟩,fun u => k (u.2.mono_left yz)⟩
  · obtain ⟨j,jq,n⟩ := Set.not_subset.mp q
    have hy : Disjoint y (insert j H) := by
      refine Set.disjoint_left.mpr ?_
      intro i z t
      rcases mem_insert_iff.mp t with rfl|v
      · exact n z
      exact Set.disjoint_left.mp f.2 z v
    obtain ⟨z,tz,yz,d⟩ := b.2 y (insert j H) ⟨H,h,j,rfl⟩ ⟨y,cy,Subset.rfl,hy⟩
    exact ⟨z,tz,⟨f.1.trans yz,d.mono_right (subset_insert _ _)⟩,
      fun u => Set.disjoint_left.mp d (u.1 jq) (mem_insert _ _)⟩

theorem comparison (valid : ∀ H ∈ L, H.Nonempty) :
    compares C L T ↔ bank C (plusOne L) T := by
  refine ⟨extract C L T,fun b => ⟨b.1,?_⟩⟩
  intro P H h Q K k eq y cy
  constructor
  · intro p n
    obtain ⟨z,tz,f,g⟩ := detect C L T valid b k cy n p
    exact (eq z tz).mp g f
  · intro q n
    obtain ⟨z,tz,f,g⟩ := detect C L T valid b h cy n q
    exact (eq z tz).mpr g f

theorem uniqueLeast (fin : C.Finite) (valid : ∀ H ∈ L, H.Nonempty) :
    compares C L (forced C (plusOne L)) ∧
    ∀ U, compares C L U → forced C (plusOne L) ⊆ U :=
  ⟨(comparison C L _ valid).mpr (works C fin _),
    fun _ h => required C (extract C L _ h)⟩

end PaperLab.Meta
