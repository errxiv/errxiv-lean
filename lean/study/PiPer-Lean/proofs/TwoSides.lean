import JointTests

/- This layer only assumes that the family of possible states is closed
   under binary intersection. No linear-algebra assumptions are used. -/
namespace PaperLab.Meta
open Set
variable {α : Type} (C : Set (Set α)) (x P N : Set α)
def closed := ∀ a ∈ C, ∀ b ∈ C, a ∩ b ∈ C
def matchesFacts (y : Set α) := P ⊆ y ∧ Disjoint y N
def generates := P ⊆ x ∧ ∀ y ∈ C, P ⊆ y → x ⊆ y
def separates := Disjoint x N ∧ ∀ y ∈ C, x ⊆ y → Disjoint y N → y = x
def isolates := matchesFacts P N x ∧ ∀ y ∈ C, matchesFacts P N y → y = x

theorem factorization (meet : closed C) (hx : x ∈ C) :
    isolates C x P N ↔ generates C x P ∧ separates C x N := by
  constructor
  · rintro ⟨⟨a,b⟩,unique⟩
    refine ⟨⟨a,fun y hy e => ?_⟩,⟨b,fun y hy inc d => unique y hy ⟨a.trans inc,d⟩⟩⟩
    have z := unique (x ∩ y) (meet x hx y hy)
      ⟨subset_inter a e, Disjoint.mono_left inter_subset_left b⟩
    exact fun i hi => (show i ∈ x ∩ y by rwa [z]).2
  · rintro ⟨⟨a,f⟩,b,g⟩
    exact ⟨⟨a,b⟩,fun y hy v => g y hy (f y hy v.1) v.2⟩

def nextState (y : Set α) :=
    y ∈ C ∧ x ⊂ y ∧ ∀ z ∈ C, x ⊂ z → z ⊆ y → z = y

theorem disjointSteps (meet : closed C) {y z : Set α}
    (a : nextState C x y) (b : nextState C x z) (ne : y ≠ z) :
    Disjoint (y \ x) (z \ x) := by
  rw [Set.disjoint_left]
  rintro i ⟨iy,ix⟩ ⟨iz,_⟩
  have step : x ⊂ y ∩ z := ⟨subset_inter a.2.1.1 b.2.1.1,fun le => ix (le ⟨iy,iz⟩)⟩
  have h := meet y a.1 z b.1
  exact ne ((a.2.2 _ h step inter_subset_left).symm.trans (b.2.2 _ h step inter_subset_right))

theorem visit (s : separates C x N) (y : Set α) (h : nextState C x y) :
    ∃ i ∈ y \ x, i ∈ N := by
  have non : ¬ Disjoint y N := by
    intro d
    exact h.2.1.ne (s.2 _ h.1 h.2.1.1 d).symm
  obtain ⟨i,a,b⟩ := Set.not_disjoint_iff.mp non
  exact ⟨i,⟨a,fun t => Set.disjoint_left.mp s.1 t b⟩,b⟩

theorem existsStep (fin : C.Finite) {z : Set α} (hz : z ∈ C) (inc : x ⊂ z) :
    ∃ y, nextState C x y ∧ y ⊆ z := by
  let D := {y ∈ C | x ⊂ y ∧ y ⊆ z}
  have f : D.Finite := fin.subset fun _ b => b.1
  obtain ⟨y,hy,l⟩ := f.exists_minimal_wrt id D (show D.Nonempty from ⟨z,hz,inc,Subset.rfl⟩)
  refine ⟨y,⟨hy.1,hy.2.1,?_⟩,hy.2.2⟩
  intro w hw s v
  exact (l w ⟨hw,s,v.trans hy.2.2⟩ v).symm

theorem hits (fin : C.Finite) :
    separates C x N ↔ Disjoint x N ∧ ∀ y, nextState C x y → ∃ i ∈ y \ x, i ∈ N := by
  refine ⟨fun s => ⟨s.1,visit C x N s⟩,?_⟩
  rintro ⟨d,b⟩
  refine ⟨d,fun z hz le off => ?_⟩
  by_contra ne
  obtain ⟨y,h,c⟩ := existsStep C x fin hz (ssubset_of_subset_of_ne le (Ne.symm ne))
  obtain ⟨i,⟨iy,_⟩,ii⟩ := b y h
  exact Set.disjoint_left.mp off (c iy) ii

def maximalAvoiding (F : Set α) := x ∈ C ∧ separates C x F

/-- If a query can demand all positives of x and exclude its separator, x
    itself must occur in every counterexample bank for that query language. -/
def bank (L : Set (Set α)) (T : Set (Set α)) := T ⊆ C ∧
    ∀ (u : Set α), ∀ F ∈ L, (∃ y ∈ C, matchesFacts u F y) → ∃ y ∈ T, matchesFacts u F y

def forced (L : Set (Set α)) := {y | ∃ F ∈ L, maximalAvoiding C y F}

theorem required {L T : Set (Set α)} (ok : bank C L T) : forced C L ⊆ T := by
  rintro u ⟨F,f,h,s⟩
  obtain ⟨y,t,v⟩ := ok.2 u F f ⟨u,h,Subset.rfl,s.1⟩
  exact (s.2 _ (ok.1 t) v.1 v.2) ▸ t

theorem works (fin : C.Finite) (L : Set (Set α)) : bank C L (forced C L) := by
  refine ⟨?_,?_⟩
  · rintro u ⟨_,_,m,_⟩
    exact m
  · rintro u F f ⟨z,hz,t⟩
    let D := {y ∈ C | matchesFacts u F y}
    have small : D.Finite := fin.subset fun _ b => b.1
    obtain ⟨y,hy,l⟩ := small.exists_maximal_wrt id D (show D.Nonempty from ⟨z,hz,t⟩)
    refine ⟨y,⟨F,f,hy.1,hy.2.2,?_⟩,hy.2⟩
    intro w hw inc d
    exact (l w ⟨hw,hy.2.1.trans inc,d⟩ inc).symm

end PaperLab.Meta
