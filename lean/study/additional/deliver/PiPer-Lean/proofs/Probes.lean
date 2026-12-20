import AllProfiles
import TranslationBank
open Set
namespace PaperLab.Probes
open CompleteEight JointLocal JointLocal.Atom Grid Meta
noncomputable section
def C : Set (Set Atom) := {v | Law v}
def L : Set (Set Atom) := {H | ∃ j, H = {j}}
def atRow (n : ℕ) : Set Atom := yes (input n)
def keep : List ℕ := [4,6,7,8,10,15,20,22,24,31,52,54,55,56,58,63,87,90,95,114,119,122,127,247]
def sample := atRow '' {i | i ∈ keep}
def testsRow (n : ℕ) (a b : Atom) : Bool :=
  !input n a && !input n b && codes.all fun m =>
    input m a || input m b || !(bits.all fun i => !input n i || input m i) || m==n
def important (n : ℕ) : Bool := bits.any fun a => bits.any fun b => testsRow n a b

theorem allBits (i : Atom) : i ∈ bits := by cases i <;> decide

theorem recover {n m : ℕ} (h : n ∈ codes) (k : m ∈ codes)
    (e : atRow n = atRow m) : n = m := by
  have f : input n = input m := by
    funext i
    have d : (input n i = true) = (input m i = true) := congrFun e i
    cases h₁ : input n i <;> cases h₂ : input m i <;> simp [h₁,h₂] at d ⊢
  exact (enumerate.2.2 n h).symm.trans ((congrArg code f).trans (enumerate.2.2 m k))

theorem indexForm (n : ℕ) (h : n ∈ codes) : atRow n ∈ C :=
  (fullRealization _).mpr (witness n h)

theorem finite : C.Finite := by
  refine ((List.finite_toSet codes).image atRow).subset ?_
  intro x h
  exact atIndex x h

theorem slots {n m : ℕ} :
    (bits.all fun i => !input n i || input m i) = true ↔ atRow n ⊆ atRow m := by
  rw [List.all_eq_true]
  constructor
  · intro a i z
    change input n i = true at z
    change input m i = true
    simpa [z] using a i (allBits i)
  · intro a i _
    cases h : input n i with
    | false => rfl
    | true => simpa using (show input m i=true from a (show i ∈ atRow n from h))

theorem avoiding (n : ℕ) (cn : n ∈ codes) (a b : Atom) :
    testsRow n a b = true ↔ maximalAvoiding C (atRow n) {a,b} := by
  simp only [testsRow,Bool.and_eq_true,Bool.not_eq_true,List.all_eq_true]
  constructor
  · rintro ⟨⟨na,nb⟩,g⟩
    refine ⟨indexForm n cn,Set.disjoint_left.mpr ?_,?_⟩
    · intro i h t
      change input n i = true at h
      simp only [mem_insert_iff,mem_singleton_iff] at t
      rcases t with rfl|rfl
      · simp [h] at na
      · simp [h] at nb
    · intro y cy t d
      obtain ⟨m,cm,eq⟩ := atIndex y cy
      change atRow m = y at eq
      subst y
      have ma : input m a ≠ true := fun p => Set.disjoint_left.mp d p (by simp)
      have mb : input m b ≠ true := fun p => Set.disjoint_left.mp d p (by simp)
      have s := g m cm
      have e : m = n := by simpa [Bool.eq_false_iff.mpr ma,Bool.eq_false_iff.mpr mb,slots.mpr t] using s
      rw [e]
  · rintro ⟨_,d,g⟩
    have off (j : Atom) (m : j ∈ ({a,b}:Set Atom)) : input n j = false :=
      Bool.eq_false_iff.mpr (fun p => Set.disjoint_left.mp d p m)
    refine ⟨⟨by simp [off a (by simp)],by simp [off b (by simp)]⟩,?_⟩
    intro m cm
    by_cases t : atRow n ⊆ atRow m
    · by_cases k : input m a = true
      · simp [k]
      by_cases v : input m b = true
      · simp [v]
      have j : Disjoint (atRow m) {a,b} := by
        refine Set.disjoint_left.mpr ?_
        intro i h f
        change input m i = true at h
        simp only [mem_insert_iff,mem_singleton_iff] at f
        rcases f with rfl|rfl <;> contradiction
      have r := recover cm cn (g _ (indexForm m cm) t j)
      simp [r]
    · simp [Bool.eq_false_iff.mpr (mt slots.mp t)]

end
end PaperLab.Probes
