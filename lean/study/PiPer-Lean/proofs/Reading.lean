import JointTests
open Set
namespace PaperLab.Reading
variable {Section Paper : Type} (refers : Section → Paper → Prop) (R : Set Paper)
def fills (i : Section) := ∃ p ∈ R, refers i p
def full := ∀ i, fills refers R i
def survives (allow : Paper → Set Paper → Prop) :=
  full refers R ∧ ∀ w : Paper, ∃ A, allow w A ∧ full refers ((R \ {w}) ∪ A)

/-- Any block of sections served by w for which a replacement alone is inadequate. -/
def obstacle (allow : Paper → Set Paper → Prop) (w : Paper) (B : Set Section) :=
  (∀ i ∈ B, refers i w) ∧ ¬ ∃ A, allow w A ∧ ∀ i ∈ B, fills refers A i

/-- Each obstacle induces an additional ordinary covering constraint.
The admissibility of the replacement may depend on the withdrawn paper,
but is independent of the original shelf. -/
theorem reduction (allow : Paper → Set Paper → Prop) :
    survives refers R allow ↔ full refers R ∧
      ∀ w B, obstacle refers allow w B → ∃ i ∈ B, fills refers (R \ {w}) i := by
  constructor
  · rintro ⟨f,s⟩
    refine ⟨f,?_⟩
    rintro w B ⟨_,n⟩
    obtain ⟨A,a,g⟩ := s w
    by_contra none
    apply n
    refine ⟨A,a,?_⟩
    intro i hi
    obtain ⟨p,u,r⟩ := g i
    rcases u with x|y
    · exact False.elim (none ⟨i,hi,p,x,r⟩)
    exact ⟨p,y,r⟩
  · rintro ⟨f,e⟩
    refine ⟨f,?_⟩
    intro w
    let B := {i | ¬ fills refers (R \ {w}) i}
    have owner : ∀ i ∈ B, refers i w := by
      intro i hi
      obtain ⟨p,h,t⟩ := f i
      by_cases eq : p = w
      · rwa [← eq]
      exact False.elim (hi ⟨p,⟨h,eq⟩,t⟩)
    have ok : ∃ A, allow w A ∧ ∀ i ∈ B, fills refers A i := by
      by_contra n
      obtain ⟨i,z,t⟩ := e w B ⟨owner,n⟩
      exact z t
    obtain ⟨A,a,r⟩ := ok
    refine ⟨A,a,?_⟩
    intro i
    by_cases h : fills refers (R \ {w}) i
    · obtain ⟨p,s,t⟩ := h
      exact ⟨p,Or.inl s,t⟩
    obtain ⟨p,s,t⟩ := r i h
    exact ⟨p,Or.inr s,t⟩

def limit (k : ℕ) (w : Paper) (A : Set Paper) := w ∉ A ∧ A.Finite ∧ A.ncard ≤ k

theorem more {k l : ℕ} (h : k ≤ l) (s : survives refers R (limit k)) :
    survives refers R (limit l) := by
  refine ⟨s.1,?_⟩
  intro w
  obtain ⟨A,⟨n,f,c⟩,q⟩ := s.2 w
  exact ⟨A,⟨n,f,c.trans h⟩,q⟩

theorem static :
    survives refers R (limit 0) ↔ full refers R ∧ ∀ w, full refers (R \ {w}) := by
  constructor
  · rintro ⟨f,h⟩
    refine ⟨f,?_⟩
    intro w
    obtain ⟨A,⟨_,fin,b⟩,g⟩ := h w
    have e : A = ∅ := (Set.ncard_eq_zero fin).mp (Nat.eq_zero_of_le_zero b)
    simpa only [e,union_empty] using g
  · rintro ⟨f,h⟩
    refine ⟨f,?_⟩
    intro w
    exact ⟨∅,⟨by simp,finite_empty,by simp⟩,by simpa only [union_empty] using h w⟩

end PaperLab.Reading
