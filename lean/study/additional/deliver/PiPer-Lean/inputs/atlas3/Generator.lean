import Isolate
namespace Separate
open Cost Complete
def covers (e : Env) (s : Finset Atom) :=
  ∀ r ∈ required e, tag (representative r) ∈ s.image tag
theorem basis (e : Env) (s : Finset Atom) : achieves e s ↔ covers e s := by
  constructor
  · intro a r hr
    obtain ⟨n,q,g,bad,other⟩ := isolate e r hr
    by_contra miss
    have ok (v : Atom) (hv : v ∈ s) : holds q v :=
      (reduceAtom q v).mpr (other _ (fun z => miss (Finset.mem_image.mpr ⟨v,hv,z⟩)))
    have good := a q g ok (representative r)
    apply bad
    cases r <;> exact good
  · intro h n F inst p g v
    apply achievesStarters e p g
    intro a ha
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨t,ht,z⟩ := Finset.mem_image.mp (h r hr)
    apply (reduceAtom p _).mpr
    rw [← z]
    exact (reduceAtom p _).mp (v t ht)

def env (s : Finset Input) : Env where
  kernel := decide (.compatible ∈ s)
  strictSize := decide (.room ∈ s)
  stableSize := decide (.small ∈ s)
  sum := decide (.preserves ∈ s)
def plain (s : Finset Input) := s.filterMap (fun x =>
  match x with
  | Input.claim a => some a
  | _ => none) (by intros a b t h k;cases a <;> cases b <;> simp_all)
theorem plainMem (s : Finset Input) (a : Atom) : a ∈ plain s ↔ Input.claim a ∈ s := by
  unfold plain
  rw [Finset.mem_filterMap]
  constructor
  · rintro ⟨i,hi,h⟩
    cases i <;> simp_all
  · exact fun h => ⟨.claim a,h,rfl⟩

theorem split (s : Finset Input) : generates s ↔ achieves (env s) (plain s) := by
  constructor
  · intro g n F inst p h k
    rcases h with ⟨a,b,c,d⟩
    simp only [env,decide_eq_true_eq] at a b c d
    apply g p
    intro i hi
    cases i with
    | claim v => exact k v ((plainMem _ _).mpr hi)
    | compatible => exact a hi
    | room => exact b hi
    | small => exact c hi
    | preserves => exact d hi
  · intro g n F inst p h
    apply g p
    · simp only [env,given,decide_eq_true_eq]
      exact ⟨h .compatible,h .room,h .small,h .preserves⟩
    · intro a ha
      exact h _ ((plainMem _ _).mp ha)

def hit (s : Finset Input) (r : Role) :=
  ∃ a : Atom, Input.claim a ∈ s ∧ tag a = tag (representative r)
theorem memo (s : Finset Input) (r : Role) :
    tag (representative r) ∈ (plain s).image tag ↔ hit s r := by
  simp only [Finset.mem_image,plainMem,hit]

theorem mixed (s : Finset Input) : generates s ↔
    hit s .gram ∧ (hit s .rank ∨ .compatible ∈ s) ∧
    (hit s .tail ∨ (.compatible ∈ s ∧ .small ∈ s)) ∧
    (hit s .positive ∨ .preserves ∈ s) := by
  rw [split,basis]
  unfold covers
  simp only [memo]
  by_cases k : Input.compatible ∈ s <;> by_cases v : Input.small ∈ s <;>
    by_cases d : Input.preserves ∈ s <;> simp [required,env,k,v,d,and_assoc]
end Separate
