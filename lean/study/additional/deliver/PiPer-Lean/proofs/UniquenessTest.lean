import SmallBank
open Set
namespace PaperLab.Focus
open Probes CompleteEight JointLocal JointLocal.Atom Grid Meta
noncomputable section

def ties : Set (Set Atom) := {y ∈ C | localL ∈ y ∧ localU ∉ y}
def chosen (n : ℕ) := input n localL && bits.any (testsRow n localU)
def indices : List ℕ := [6,10,22,54,58,90,114,122]
def panel := atRow '' {n | n ∈ indices}

theorem characterization (j : Atom) (y : Set Atom) :
    maximalAvoiding ties y {j} ↔
      localL ∈ y ∧ maximalAvoiding C y {localU,j} := by
  constructor
  · rintro ⟨⟨c,b,v⟩,d,m⟩
    refine ⟨b,c,Set.disjoint_left.mpr ?_,?_⟩
    · intro a z k
      rcases mem_insert_iff.mp k with rfl | t
      · exact v z
      exact Set.disjoint_left.mp d z t
    intro z cz ext off
    exact m z ⟨cz,ext b,fun hit => Set.disjoint_left.mp off hit (by simp)⟩ ext
      (off.mono_right (subset_insert _ _))
  · rintro ⟨b,c,d,m⟩
    refine ⟨⟨c,b,fun v => Set.disjoint_left.mp d v (by simp)⟩,d.mono_right (subset_insert _ _),?_⟩
    rintro z ⟨cz,_,nv⟩ ext off
    refine m z cz ext (Set.disjoint_left.mpr ?_)
    intro a t k
    rcases mem_insert_iff.mp k with rfl | i
    · exact nv t
    exact Set.disjoint_left.mp off t i

set_option maxHeartbeats 1000000 in
theorem enumeration : codes.filter chosen = indices := by decide

theorem listed (n : ℕ) :
    n ∈ indices ↔ n ∈ codes ∧ atRow n ∈ forced ties L := by
  rw [← enumeration,List.mem_filter]
  simp only [chosen,Bool.and_eq_true,List.any_eq_true]
  constructor
  · rintro ⟨cn,b,j,_,m⟩
    exact ⟨cn,{j},⟨j,rfl⟩,(characterization _ _).mpr ⟨b,(avoiding _ cn _ _).mp m⟩⟩
  · rintro ⟨cn,_,⟨j,rfl⟩,h⟩
    obtain ⟨b,m⟩ := (characterization _ _).mp h
    exact ⟨cn,b,j,allBits j,(avoiding _ cn _ _).mpr m⟩

theorem panel_eq : panel = forced ties L := by
  ext y
  constructor
  · rintro ⟨n,h,rfl⟩
    exact ((listed n).mp h).2
  · intro h
    have c : y ∈ C := by obtain ⟨_,_,v,_⟩ := h;exact v.1
    obtain ⟨n,cn,e⟩ := atIndex _ c
    change atRow n = y at e
    subst y
    exact ⟨_,(listed n).mpr ⟨cn,h⟩,rfl⟩

theorem optimal : bank ties L panel ∧ panel.ncard = 8 ∧
    ∀ T, bank ties L T → panel ⊆ T := by
  refine ⟨panel_eq.symm ▸ works ties (Probes.finite.subset fun _ h => h.1) L,?_,?_⟩
  · have h : InjOn atRow {n | n ∈ indices} :=
      fun _ a _ b e => recover ((listed _).mp a).1 ((listed _).mp b).1 e
    rw [panel,Set.ncard_image_of_injOn h,
      show {n | n ∈ indices} = (indices.toFinset : Set ℕ) by ext;simp,Set.ncard_coe_Finset]
    decide
  · intro T h
    rw [panel_eq]
    exact required _ h

def premise (P : Set Atom) (j : Atom) (v : Set Atom) :=
  ((P ⊆ v ∧ localU ∈ v) → j ∈ v) ↔ ((P ⊆ v ∧ localL ∈ v) → j ∈ v)
def result (P : Set Atom) (v : Set Atom) :=
  (P ⊆ v → localU ∈ v) ↔ (P ⊆ v → localL ∈ v)

theorem diff (P : Set Atom) (j : Atom) {v : Set Atom} (h : v ∈ C) :
    ¬ premise P j v ↔ v ∈ ties ∧ matchesFacts P {j} v := by
  have w : localU ∈ v → localL ∈ v := fun t => (h.2.2.2.1 t).2
  simp only [premise,ties,Set.mem_setOf_eq,h,true_and,matchesFacts,Set.disjoint_singleton_right]
  tauto

theorem equivalent (P : Set Atom) (j : Atom) :
    (everywhere fun v => premise P j v) ↔ ∀ n ∈ indices, premise P j (atRow n) := by
  rw [decideAll]
  constructor
  · exact fun a n h => a n ((listed n).mp h).1
  intro a n cn
  by_contra bad
  obtain ⟨t,k⟩ := (diff P j (indexForm _ cn)).mp bad
  obtain ⟨v,h,m⟩ := optimal.1.2 P {j} ⟨j,rfl⟩ ⟨_,t,k⟩
  obtain ⟨u,i,rfl⟩ := h
  exact (diff P j (indexForm _ ((listed _).mp i).1)).mpr
    ⟨optimal.1.1 ⟨_,i,rfl⟩,m⟩ (a u i)

theorem result_equiv (P : Set Atom) (v : Set Atom) (h : v ∈ C) :
    result P v ↔ premise P localU v := by
  have w : localU ∈ v → localL ∈ v := fun t => (h.2.2.2.1 t).2
  unfold result premise
  tauto

theorem checkResult (P : Set Atom) :
    (everywhere fun v => result P v) ↔ ∀ n ∈ indices, result P (atRow n) := by
  rw [decideAll]
  constructor
  · exact fun a n h => a n ((listed n).mp h).1
  intro a n h
  apply (result_equiv _ _ (indexForm _ h)).mpr
  apply (decideAll _).mp ((equivalent P localU).mpr ?_) n h
  exact fun k c => (result_equiv _ _ (indexForm _ ((listed k).mp c).1)).mp (a k c)

theorem essential {T : Set (Set Atom)} (ok : T ⊆ C)
    (tests : ∀ P j, (∀ y ∈ T, premise P j y) → everywhere (fun y => premise P j y)) :
    panel ⊆ T ∧ 8 ≤ T.ncard := by
  have b : bank ties L (T ∩ ties) := by
    refine ⟨inter_subset_right,?_⟩
    rintro P _ ⟨j,rfl⟩ ⟨y,yt,m⟩
    by_contra none
    have q : ∀ z ∈ T, premise P j z := by
      intro z t
      by_contra bad
      obtain ⟨u,k⟩ := (diff P j (ok t)).mp bad
      exact none ⟨_,⟨t,u⟩,k⟩
    have f := (decideAll _).mp (tests P j q)
    obtain ⟨n,h,e⟩ := atIndex _ yt.1
    change atRow n = y at e
    subst y
    exact (diff P j yt.1).mpr ⟨yt,m⟩ (f n h)
  have s := (optimal.2.2 _ b).trans inter_subset_left
  exact ⟨s,optimal.2.1 ▸ (ncard_le_ncard s (Probes.finite.subset ok))⟩

end
end PaperLab.Focus
