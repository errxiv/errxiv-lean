import Recipes
namespace Separate
open Cost
def third := insert Input.small tail
theorem parts {x : Tuple} (m : x ∈ recipes) :
    x.1 ∈ first ∧ x.2.1.1 ∈ rank ∧ x.2.1.2 ∈ third ∧ x.2.2 ∈ last := by
  obtain ⟨a,⟨b,c⟩,d⟩ := x
  simp only [recipes,pairs,Finset.mem_product,Finset.mem_insert,Prod.mk.injEq] at m
  obtain ⟨ha,h,hd⟩ := m
  rcases h with ⟨rfl,rfl⟩|⟨hb,hc⟩
  · exact ⟨ha,by change Input.compatible ∈ rank;decide,Finset.mem_insert_self _ _,hd⟩
  exact ⟨ha,hb,Finset.mem_insert_of_mem hc,hd⟩

theorem apart {a b c d : Input} (ha : a ∈ first) (hb : b ∈ rank)
    (hc : c ∈ third) (hd : d ∈ last) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  exact ⟨fun e => Finset.disjoint_left.mp (by decide : Disjoint first rank) ha (e.symm ▸ hb),
    fun e => Finset.disjoint_left.mp (by decide : Disjoint first third) ha (e.symm ▸ hc),
    fun e => Finset.disjoint_left.mp (by decide : Disjoint first last) ha (e.symm ▸ hd),
    fun e => Finset.disjoint_left.mp (by decide : Disjoint rank third) hb (e.symm ▸ hc),
    fun e => Finset.disjoint_left.mp (by decide : Disjoint rank last) hb (e.symm ▸ hd),
    fun e => Finset.disjoint_left.mp (by decide : Disjoint third last) hc (e.symm ▸ hd)⟩

theorem four {d : Tuple} (m : d ∈ recipes) : (pick d).card = 4 := by
  obtain ⟨a,b,c,f⟩ := parts m
  obtain ⟨ab,ac,af,bc,bf,cf⟩ := apart a b c f
  simp [pick,ab,ac,af,bc,bf,cf]

theorem unique : Set.InjOn pick (recipes : Set Tuple) := by
  intro x hx y hy eq
  obtain ⟨a,b,c,d⟩ := parts hx
  obtain ⟨u,v,w,z⟩ := parts hy
  obtain ⟨ab,ac,ad,_,_,_⟩ := apart a v w z
  obtain ⟨ba,_,_,bc,bd,_⟩ := apart u b w z
  obtain ⟨_,ca,_,cb,_,cd⟩ := apart u v c z
  obtain ⟨_,_,da,_,db,dc⟩ := apart u v w d
  have t : pick x ⊆ pick y := eq.le
  simp only [pick,Finset.insert_subset_iff,Finset.singleton_subset_iff,Finset.mem_insert,
    Finset.mem_singleton] at t
  simp only [ab,ac,ad,Ne.symm ba,bc,bd,Ne.symm ca,Ne.symm cb,cd,Ne.symm da,Ne.symm db,
    Ne.symm dc,or_false,false_or] at t
  exact Prod.ext t.1 (Prod.ext (Prod.ext t.2.1 t.2.2.1) t.2.2.2)

theorem count : sets.card = 195 := by
  rw [sets,Finset.card_image_of_injOn unique,recipes,Finset.card_product,Finset.card_product,
    show first.card = 3 by decide,show pairs.card = 13 by decide,show last.card = 5 by decide]

def minimal (s : Finset Input) := generates s ∧ ∀ t, t ⊆ s → generates t → t = s

theorem minimum (s : Finset Input) :
    s ∈ sets ↔ generates s ∧ s.card = 4 := by
  constructor
  · intro h
    obtain ⟨d,m,rfl⟩ := Finset.mem_image.mp h
    exact ⟨(formula _).mpr ⟨d,m,Finset.Subset.refl _⟩,four m⟩
  · rintro ⟨g,q⟩
    obtain ⟨d,m,v⟩ := (formula _).mp g
    exact Finset.mem_image.mpr ⟨d,m,Finset.eq_of_subset_of_card_le v (by rw [q,four m])⟩

theorem allMinimal (s : Finset Input) : minimal s ↔ s ∈ sets := by
  constructor
  · rintro ⟨g,small⟩
    obtain ⟨d,m,v⟩ := (formula _).mp g
    exact Finset.mem_image.mpr ⟨d,m,small _ v ((formula _).mpr ⟨d,m,Finset.Subset.refl _⟩)⟩
  · intro h
    obtain ⟨g,k⟩ := (minimum s).mp h
    exact ⟨g,fun t ht z => Finset.eq_of_subset_of_card_le ht (k.le.trans (lowerBound t z))⟩
end Separate
