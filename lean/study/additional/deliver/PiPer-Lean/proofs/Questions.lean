import AllProfiles
open CompleteEight JointLocal
namespace PaperLab.Grid
noncomputable section
inductive Strategy where
 | found (n : ℕ)
 | test (j : Atom) (onYes onNo : Strategy)

namespace Strategy
def height : Strategy → ℕ
  | .found _ => 0
  | .test _ a b => max a.height b.height + 1
def leaves : Strategy → List ℕ
  | .found n => [n]
  | .test _ a b => a.leaves ++ b.leaves
def apply (t : Test) : Strategy → ℕ
  | .found n => n
  | .test j a b => if t j then a.apply t else b.apply t

theorem member (t : Test) (s : Strategy) : s.apply t ∈ s.leaves := by
  induction s with
  | found n => simp [apply,leaves]
  | test j a b ha hb =>
    simp only [apply,leaves,List.mem_append]
    split
    · exact Or.inl ha
    · exact Or.inr hb

theorem sizeBound (s : Strategy) : s.leaves.length ≤ 2^s.height := by
  induction s with
  | found n => simp [leaves,height]
  | test j a b ha hb =>
    rw [leaves,List.length_append,height,pow_succ]
    have f := ha.trans (Nat.pow_le_pow_right (by decide) (le_max_left a.height b.height))
    have g := hb.trans (Nat.pow_le_pow_right (by decide) (le_max_right a.height b.height))
    omega

def correct (s : Strategy) := ∀ n ∈ codes, s.apply (input n) = n

theorem needSix (s : Strategy) (ok : s.correct) : 6 ≤ s.height := by
  have sub : codes ⊆ s.leaves := by
    intro n m
    exact (ok n m) ▸ (member (input n) s)
  have bound := (enumerate.2.1.subperm sub).length_le.trans (sizeBound s)
  rw [enumerate.1] at bound
  by_contra! no
  exact (by decide : ¬(34 ≤ 2^5)) (bound.trans (Nat.pow_le_pow_right (by decide) (by omega)))

def exampleTree : Strategy :=
  (.test .approx
    (.test .inject
      (.test .globalL
        (.test .gram
          (.test .globalU
            (.found 255)
            (.found 127))
          (.test .globalU
            (.found 247)
            (.found 119)))
        (.test .localU
          (.test .gram
            (.found 63)
            (.found 55))
          (.test .localL
            (.found 54)
            (.found 52))))
      (.test .localU
        (.test .gram
          (.test .shortest
            (.test .globalL
              (.found 95)
              (.found 31))
            (.found 15))
          (.test .shortest
            (.test .globalL
              (.found 87)
              (.found 23))
            (.found 7)))
        (.test .localL
          (.test .shortest
            (.found 22)
            (.found 6))
          (.test .shortest
            (.found 20)
            (.found 4)))))
    (.test .localL
      (.test .gram
        (.test .inject
          (.test .globalL
            (.found 122)
            (.found 58))
          (.test .shortest
            (.test .globalL
              (.found 90)
              (.found 26))
            (.found 10)))
        (.test .inject
          (.test .globalL
            (.found 114)
            (.found 50))
          (.test .shortest
            (.test .globalL
              (.found 82)
              (.found 18))
            (.found 2))))
      (.test .gram
        (.test .shortest
          (.test .inject
            (.found 56)
            (.found 24))
          (.found 8))
        (.test .shortest
          (.test .inject
            (.found 48)
            (.found 16))
          (.found 0)))))

theorem six : exampleTree.correct ∧ exampleTree.height = 6 := by
  refine ⟨?_,by decide⟩
  intro n h
  simp only [codes,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem anyTest (s : Strategy) (h : s.correct) (t : Test) (ok : Law (yes t)) :
    input (s.apply t) = t := by
  obtain ⟨m,f⟩ := compress t ok
  have q := h _ m
  rw [f] at q
  rwa [q]

end Strategy

theorem neighbors (i : Atom) : ∃ m n : ℕ, m ∈ codes ∧ n ∈ codes ∧ m ≠ n ∧
    ∀ j : Atom, j ≠ i → input m j = input n j := by
  cases i
  · exact ⟨119,247,by decide,by decide,by decide,by intro j;cases j <;> decide⟩
  · exact ⟨18,82,by decide,by decide,by decide,by intro j;cases j <;> decide⟩
  · exact ⟨16,48,by decide,by decide,by decide,by intro j;cases j <;> decide⟩
  · exact ⟨0,16,by decide,by decide,by decide,by intro j;cases j <;> decide⟩
  · exact ⟨0,8,by decide,by decide,by decide,by intro j;cases j <;> decide⟩
  · exact ⟨0,4,by decide,by decide,by decide,by intro j;cases j <;> decide⟩
  · exact ⟨0,2,by decide,by decide,by decide,by intro j;cases j <;> decide⟩
  · exact ⟨6,7,by decide,by decide,by decide,by intro j;cases j <;> decide⟩

def staticIdentifies (s : Finset Atom) := ∀ m ∈ codes, ∀ n ∈ codes,
  (∀ j ∈ s, input m j = input n j) → m = n

theorem staticNeedsAll (s : Finset Atom) : staticIdentifies s ↔ s = Finset.univ := by
  constructor
  · intro h
    apply Finset.eq_univ_of_forall
    intro i
    by_contra miss
    obtain ⟨m,n,u,v,ne,eq⟩ := neighbors i
    exact ne (h m u n v (fun j hj => eq j (by rintro rfl;contradiction)))
  · rintro rfl m hm n hn p
    have t : input m = input n := funext fun j => p j (Finset.mem_univ _)
    exact (enumerate.2.2 m hm).symm.trans ((congrArg code t).trans (enumerate.2.2 n hn))
end
end PaperLab.Grid
