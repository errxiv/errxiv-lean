import CheckProfiles
open Finset
namespace FourContexts
inductive Atom where
  | upper | lip | convex | dual
  | proj | scale | native
  | cap | resid | floor
  | strict | weak | inj | shortest
  deriving DecidableEq
open Atom

def model (x : Atom → Bool) :=
  GradCases.realizes (x convex) (x upper) (x lip) (x dual) ∧
  MetricCases.realizes (x proj) (x scale) (x native) ∧
  PivotCases.realizes (x cap) (x resid) (x floor) ∧
  GaugeModel.realizes (x strict) (x weak) (x inj) (x shortest)

theorem characterize (x : Atom → Bool) : model x ↔
    GradCases.consistent (x convex) (x upper) (x lip) (x dual) ∧
    (x native ↔ x proj ∧ x scale) ∧
    ((x floor → x resid) ∧ (x cap ∧ x resid → x floor)) ∧
    ((x strict → x weak ∧ x inj) ∧ (x weak → x shortest) ∧ (x inj → x shortest)) := by
  rw [model,GradCases.exactly,MetricCases.exactly,PivotCases.exactly,GaugeModel.exactly]

def generates (s : Finset Atom) := ∀ x, model x → (∀ a ∈ s, x a = true) → ∀ a, x a = true
def avoid (t : Finset Atom) (a : Atom) := decide (a ∉ t)
def needed (s : Finset Atom) :=
    (dual ∈ s ∨ convex ∈ s ∧ (upper ∈ s ∨ lip ∈ s)) ∧
    (native ∈ s ∨ proj ∈ s ∧ scale ∈ s) ∧
    (cap ∈ s ∧ (resid ∈ s ∨ floor ∈ s)) ∧ strict ∈ s

theorem hit {s : Finset Atom} (h : generates s) (t : Finset Atom)
    (ok : model (avoid t)) (ne : t.Nonempty) : ∃ a ∈ t, a ∈ s := by
  by_contra! p
  have sat (a) (i : a ∈ s) : avoid t a = true :=
    decide_eq_true (fun m => p a m i)
  obtain ⟨a,i⟩ := ne
  exact of_decide_eq_true (h _ ok sat a) i

theorem necessary {s : Finset Atom} (h : generates s) : needed s := by
  have f := hit h {dual,convex} (by rw [characterize];unfold GradCases.consistent;decide) (by simp)
  have g := hit h {dual,upper,lip} (by rw [characterize];unfold GradCases.consistent;decide) (by simp)
  have a := hit h {proj,native} (by rw [characterize];unfold GradCases.consistent;decide) (by simp)
  have b := hit h {scale,native} (by rw [characterize];unfold GradCases.consistent;decide) (by simp)
  have c := hit h {cap} (by rw [characterize];unfold GradCases.consistent;decide) (by simp)
  have p := hit h {resid,floor} (by rw [characterize];unfold GradCases.consistent;decide) (by simp)
  have r := hit h {strict} (by rw [characterize];unfold GradCases.consistent;decide) (by simp)
  simp [exists_mem_insert] at f g a b c p r
  refine ⟨?_,?_,⟨c,p⟩,r⟩
  · exact (or_and_left).mpr ⟨f,g⟩
  · rw [or_comm] at a b
    exact (or_and_left).mpr ⟨a,b⟩

theorem enough {s : Finset Atom} (h : needed s) : generates s := by
  intro x m z
  obtain ⟨⟨l,d,w⟩,e,⟨b,g⟩,t,short,_⟩ := (characterize x).mp m
  obtain ⟨u,v,⟨q,r⟩,k⟩ := h
  have u' : x dual := by
    rcases u with c|⟨c,y|y⟩
    · exact z _ c
    · exact w.mpr ⟨z _ c,z _ y⟩
    · exact w.mpr ⟨z _ c,l (z _ y)⟩
  have v' : x native := by
    rcases v with c|⟨a,f⟩
    · exact z _ c
    · exact e.mpr ⟨z _ a,z _ f⟩
  have r' : x floor := r.elim (fun c => g ⟨z _ q,z _ c⟩) (z _)
  have st := z _ k
  intro a
  cases a
  · exact l (d u')
  · exact d u'
  · exact (w.mp u').1
  · exact u'
  · exact (e.mp v').1
  · exact (e.mp v').2
  · exact v'
  · exact z _ q
  · exact b r'
  · exact r'
  · exact st
  · exact (t st).1
  · exact (t st).2
  · exact short (t st).1

theorem criterion (s : Finset Atom) : generates s ↔ needed s := ⟨necessary,enough⟩
end FourContexts
