import Generator
namespace Separate
open Cost Complete
abbrev Tuple := Input × ((Input × Input) × Input)
def first : Finset Input := [.claim .coherence,.claim .pairBound,.claim .pairSides].toFinset
def rank : Finset Input := [.claim .lower,.claim .pairLower,.compatible].toFinset
def tail : Finset Input := [.claim .strong,.claim .competitors,.claim .fraction,.claim .margin].toFinset
def last : Finset Input := [.claim .determined,.claim .escape,.claim .signs,.claim .outsideOnly,.preserves].toFinset
def pairs := insert (Input.compatible,Input.small) (rank ×ˢ tail)
def recipes : Finset Tuple := first ×ˢ (pairs ×ˢ last)
def pick (d : Tuple) : Finset Input := {d.1,d.2.1.1,d.2.1.2,d.2.2}
def sets := recipes.image pick

def src (r : Role) : Finset Input :=
  match r with
  | .gram => first
  | .rank => rank.erase .compatible
  | .tail => tail
  | .positive => last.erase .preserves
set_option maxHeartbeats 800000 in
theorem srcSpec (a : Atom) (r : Role) : .claim a ∈ src r ↔ tag a = tag (representative r) := by
  cases r <;> cases a <;> decide
theorem srcReverse (i : Input) (r : Role) (h : i ∈ src r) : ∃ a, i = Input.claim a := by
  cases i with
  | claim a => exact ⟨a,rfl⟩
  | _ => cases r <;> exfalso <;> revert h <;> decide

theorem srcHit (s : Finset Input) (r : Role) :
    hit s r ↔ ∃ i ∈ src r, i ∈ s := by
  constructor
  · rintro ⟨a,ha,h⟩
    exact ⟨_,(srcSpec a r).mpr h,ha⟩
  · rintro ⟨i,hi,h⟩
    obtain ⟨a,rfl⟩ := srcReverse i r hi
    exact ⟨a,h,(srcSpec _ _).mp hi⟩

theorem formula (s : Finset Input) : generates s ↔ ∃ d ∈ recipes, pick d ⊆ s := by
  rw [mixed]
  simp only [srcHit,src]
  constructor
  · rintro ⟨⟨a,ha,ma⟩,l,b,v⟩
    have pos : ∃ d ∈ last, d ∈ s := by
      rcases v with ⟨d,hd,md⟩|h
      · exact ⟨d,Finset.mem_of_mem_erase hd,md⟩
      · exact ⟨.preserves,by decide,h⟩
    obtain ⟨d,hd,md⟩ := pos
    have mid : ∃ z ∈ pairs, z.1 ∈ s ∧ z.2 ∈ s := by
      rcases b with ⟨c,hc,mc⟩|⟨k,t⟩
      · rcases l with ⟨i,hi,mi⟩|h
        · exact ⟨(i,c),Finset.mem_insert_of_mem (Finset.mem_product.mpr
            ⟨Finset.mem_of_mem_erase hi,hc⟩),mi,mc⟩
        · exact ⟨(.compatible,c),Finset.mem_insert_of_mem
            (Finset.mem_product.mpr ⟨by change Input.compatible ∈ rank;decide,hc⟩),h,mc⟩
      · exact ⟨_,Finset.mem_insert_self _ _,k,t⟩
    obtain ⟨z,hz,h1,h2⟩ := mid
    exact ⟨(a,z,d),Finset.mem_product.mpr ⟨ha,Finset.mem_product.mpr ⟨hz,hd⟩⟩,
      by simp [pick,Finset.insert_subset_iff,ma,md,h1,h2]⟩
  · rintro ⟨⟨a,⟨b,c⟩,d⟩,mem,sub⟩
    simp only [recipes,pairs,Finset.mem_product,Finset.mem_insert,Prod.mk.injEq] at mem
    simp only [pick,Finset.insert_subset_iff,Finset.singleton_subset_iff] at sub
    obtain ⟨ha,hmid,hd⟩ := mem
    obtain ⟨ma,mb,mc,md⟩ := sub
    refine ⟨⟨a,ha,ma⟩,?_,?_,?_⟩
    · rcases hmid with ⟨rfl,_⟩|⟨hb,_⟩
      · exact Or.inr mb
      by_cases k : b = .compatible
      · exact Or.inr (k ▸ mb)
      exact Or.inl ⟨b,Finset.mem_erase.mpr ⟨k,hb⟩,mb⟩
    · rcases hmid with ⟨rfl,rfl⟩|⟨_,hc⟩
      · exact Or.inr ⟨mb,mc⟩
      · exact Or.inl ⟨c,hc,mc⟩
    · by_cases k : d = .preserves
      · exact Or.inr (k ▸ md)
      exact Or.inl ⟨d,Finset.mem_erase.mpr ⟨k,hd⟩,md⟩
end Separate
