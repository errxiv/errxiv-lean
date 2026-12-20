import Probes
open Set
namespace PaperLab.Probes
open CompleteEight JointLocal JointLocal.Atom Grid Meta
noncomputable section

theorem heads (H : Set Atom) (h : H ∈ L) : H.Nonempty := by
  obtain ⟨j,rfl⟩ := h
  exact ⟨j,rfl⟩

theorem characterization (n : ℕ) (h : n ∈ codes) :
    important n = true ↔ atRow n ∈ forced C (plusOne L) := by
  simp only [important,List.any_eq_true]
  constructor
  · rintro ⟨a,_,b,_,t⟩
    exact ⟨{a,b},⟨{b},⟨b,rfl⟩,a,rfl⟩,(avoiding n h a b).mp t⟩
  · rintro ⟨_,⟨_,⟨b,rfl⟩,a,rfl⟩,f⟩
    exact ⟨a,allBits _,b,allBits _,(avoiding n h a b).mpr f⟩

set_option maxHeartbeats 4000000 in
theorem selected : codes.filter important = keep := by decide

theorem allKept {n : ℕ} : n ∈ keep ↔ n ∈ codes ∧ important n = true := by
  rw [← selected,List.mem_filter]

theorem identity : sample = forced C (plusOne L) := by
  ext t
  constructor
  · rintro ⟨n,h,rfl⟩
    obtain ⟨m,k⟩ := allKept.mp h
    exact (characterization n m).mp k
  · intro h
    have a₀ : t ∈ C := by obtain ⟨_,_,v,_⟩ := h;exact v
    obtain ⟨n,m,e⟩ := atIndex t a₀
    change atRow n = t at e
    subst t
    exact ⟨n,allKept.mpr ⟨m,(characterization n m).mpr h⟩,rfl⟩

theorem count : sample.ncard = 24 := by
  have v : InjOn atRow {n | n ∈ keep} :=
    fun _ a _ b c => recover (allKept.mp a).1 (allKept.mp b).1 c
  rw [sample,Set.ncard_image_of_injOn v,show {n | n ∈ keep} = (keep.toFinset:Set ℕ) by ext; simp]
  have k : keep.toFinset.card = 24 := by decide
  rwa [Set.ncard_coe_Finset]

theorem optimal : compares C L sample ∧ sample.ncard=24 ∧
    ∀ T, compares C L T → sample ⊆ T ∧ 24 ≤ T.ncard := by
  obtain ⟨a,b⟩ := uniqueLeast C L finite heads
  rw [← identity] at a b
  refine ⟨a,count,fun T h => ⟨b T h,?_⟩⟩
  exact count ▸ (ncard_le_ncard (b T h) (finite.subset h.1))

/-- Reading across all real instruments is equivalent to testing the 24 cases. -/
theorem compareActual (P Q : Set Atom) (j k : Atom) :
    (everywhere fun v => clause P {j} v ↔ clause Q {k} v) ↔
    ∀ n ∈ keep, clause P {j} (atRow n) ↔ clause Q {k} (atRow n) := by
  rw [decideAll]
  constructor
  · exact fun u n h => u n (allKept.mp h).1
  · intro a n h
    apply optimal.1.2 P {j} ⟨j,rfl⟩ Q {k} ⟨k,rfl⟩ _ _ (indexForm n h)
    rintro _ ⟨m,l,rfl⟩
    exact a m l

theorem nineMiss :
    (∀ t ∈ tests, ((yes t shortest → yes t globalL) ↔ (yes t inject → yes t globalL))) ∧
    concrete (atRow 20) ∧
    ¬ ((shortest ∈ atRow 20 → globalL ∈ atRow 20) ↔
       (inject ∈ atRow 20 → globalL ∈ atRow 20)) := by
  refine ⟨?_,witness 20 (by decide),?_⟩
  · intro t ht
    simp only [tests,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold yes <;> decide
  · change ¬ ((input 20 shortest = true → input 20 globalL = true) ↔
       (input 20 inject = true → input 20 globalL = true))
    decide

end
end PaperLab.Probes
