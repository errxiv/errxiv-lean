import Cost
namespace Cost
open Sources Atlas
structure Env where
  kernel : Bool
  strictSize : Bool
  stableSize : Bool
  sum : Bool

variable {n : ℕ} {F : Type} [AddCommGroup F]
def given (e : Env) (p : Model n F) : Prop :=
  (e.kernel → compatible p) ∧ (e.strictSize → room p) ∧ (e.stableSize → small p) ∧
  (e.sum → Positive.preserves p.A)
def required (e : Env) : Finset Role :=
  insert .gram ((if e.kernel then ∅ else {.rank}) ∪
    (if e.kernel && e.stableSize then ∅ else {.tail}) ∪ (if e.sum then ∅ else {.positive}))

def achieves (e : Env) (s : Finset Atom) :=
  ∀ {n : ℕ} {F : Type} [AddCommGroup F] (p : Model n F), given e p →
    (∀ a ∈ s, holds p a) → ∀ a, holds p a
noncomputable def test (e : Env) (r : Role) : Model 4 V :=
  if r = .tail ∧ e.stableSize then alt else witness r

theorem failure (e : Env) (r : Role) : ¬anchor (test e r) r := by
  unfold test
  split
  · rename_i h
    rw [h.1]
    exact alternativeStrong.2.2.2.2.2.2
  · exact apart r

theorem passesAtom (e : Env) (r : Role) (a : Atom) (h : fromRole a ≠ r) :
    holds (test e r) a := by
  apply derive
  unfold test
  split
  · rename_i g
    obtain ⟨_,_,_,m,l,d,_⟩ := alternativeStrong
    rw [g.1] at h
    generalize fromRole a = t at h ⊢
    cases t <;> first | assumption | exact (h rfl).elim
  · exact other _ _ h

theorem admissible (e : Env) (r : Role) (h : r ∈ required e) : given e (test e r) := by
  obtain ⟨ak,asmall,ar,ap,_,_,_,_⟩ := indispensableMu
  obtain ⟨_,_,_,bp,bsmall,_⟩ := indispensableLower
  obtain ⟨ck,cr,cp,_,_,_,_⟩ := indispensableStrong
  obtain ⟨dk,dsmall,dr,_,_,_,_⟩ := indispensableDet
  obtain ⟨xs,xr,xp,_,_,_,_⟩ := alternativeStrong
  cases r with
  | gram =>
    have eq : test e .gram = noMu := by simp [test,witness]
    rw [eq]
    exact ⟨fun _ => ak,fun _ => ar,fun _ => asmall,fun _ => ap⟩
  | rank =>
    have eq : test e .rank = noLower := by simp [test,witness]
    rw [eq]
    refine ⟨fun k => ?_,fun _ => smallRoom _ bsmall,fun _ => bsmall,fun _ => bp⟩
    simp [required,k] at h
    split_ifs at h <;> simp at h
  | positive =>
    have eq : test e .positive = baseFrame false := by simp [test,witness]
    rw [eq]
    refine ⟨fun _ => dk,fun _ => dr,fun _ => dsmall,fun k => ?_⟩
    simp [required,k] at h
    split_ifs at h <;> simp at h
  | tail =>
    by_cases a : e.stableSize
    · have eq : test e .tail = alt := by simp [test,a]
      rw [eq]
      refine ⟨fun k => ?_,fun _ => xr,fun _ => xs,fun _ => xp⟩
      simp [required,k,a] at h
      split_ifs at h <;> simp at h
    · have eq : test e .tail = noStrong := by simp [test,a,witness]
      rw [eq]
      exact ⟨fun _ => ck,fun _ => cr,fun k => (a k).elim,fun _ => cp⟩

theorem minSize (e : Env) (s : Finset Atom) (g : achieves e s) :
    (required e).card ≤ s.card := by
  have sub : required e ⊆ s.image fromRole := by
    intro r hr
    by_contra bad
    have ok := g (test e r) (admissible e r hr)
      (fun a ha => passesAtom e r a (fun eq => bad (Finset.mem_image.mpr ⟨a,ha,eq⟩))) (representative r)
    apply failure e r
    cases r <;> exact ok
  exact (Finset.card_le_card sub).trans Finset.card_image_le

def starters (e : Env) := (required e).image representative

theorem achievesStarters (e : Env) : achieves e (starters e) := by
  intro n F inst p extra haveIt a
  have src (r : Role) (hr : r ∈ required e) : anchor p r := by
    have z := haveIt (representative r) (Finset.mem_image.mpr ⟨r,hr,rfl⟩)
    cases r <;> exact z
  have m : coherence p := src .gram (by simp [required])
  have l : lower p := by
    by_cases k : e.kernel
    · exact gramLower p (extra.1 k) m
    · exact src .rank (by simp [required,k])
  have s : strong p := by
    by_cases k : e.kernel && e.stableSize
    · obtain ⟨u,v⟩ := Bool.and_eq_true _ _ |>.mp k
      exact gramStable p (extra.1 u) (extra.2.2.1 v) m
    · exact src .tail (by simp [required,k])
  have d : determined p := by
    by_cases su : e.sum
    · exact consequence p s (extra.2.2.2 su)
    · exact src .positive (by simp [required,su])
  apply derive
  cases fromRole a <;> assumption

theorem allProfiles (e : Env) :
    achieves e (starters e) ∧ (starters e).card = (required e).card ∧
    ∀ s, achieves e s → (required e).card ≤ s.card :=
  ⟨achievesStarters e,le_antisymm Finset.card_image_le (minSize _ _ (achievesStarters e)),minSize e⟩
end Cost
