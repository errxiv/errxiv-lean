import FourContexts
open Finset
namespace FourContexts
open Atom
noncomputable section
variable (c : Atom → ℝ)

def base (a : Option Bool) (b p : Bool) : Finset Atom :=
  (match a with
    | none => {dual}
    | some false => {convex,upper}
    | some true => {convex,lip}) ∪
  (if b then {proj,scale} else {native}) ∪
  {cap,if p then floor else resid,strict}

def gPrice (a : Option Bool) : ℝ :=
  match a with
  | none => c dual
  | some false => c convex + c upper
  | some true => c convex + c lip
def mPrice (b : Bool) : ℝ := if b then c proj + c scale else c native
def pPrice (p : Bool) : ℝ := if p then c floor else c resid

def total (s : Finset Atom) := ∑ a ∈ s,c a
def value :=
  min (c dual) (c convex + min (c upper) (c lip)) +
  min (c native) (c proj + c scale) + c cap + min (c resid) (c floor) + c strict

theorem solves (a b p) : generates (base a b p) := by
  apply enough
  rcases a with _|(_|_) <;> cases b <;> cases p <;> simp [base,needed]

theorem charge (a b p) : total c (base a b p) =
    gPrice c a + mPrice c b + c cap + pPrice c p + c strict := by
  have singleton_union (x : Atom) (s : Finset Atom) : {x} ∪ s = insert x s := by ext; simp
  rcases a with _|(_|_) <;> cases b <;> cases p <;>
    simp [base,total,gPrice,mPrice,pPrice,insert_union,union_insert,singleton_union] <;> ring

theorem fits (s : Finset Atom) (h : generates s) : ∃ a b p, base a b p ⊆ s := by
  obtain ⟨x,y,⟨u,z⟩,k⟩ := necessary h
  rcases x with f|⟨f,i|i⟩ <;> rcases y with v|⟨v,w⟩ <;> rcases z with l|l
  · exact ⟨none,false,false,by simp [base,insert_subset_iff,union_subset_iff, *]⟩
  · exact ⟨none,false,true,by simp [base,insert_subset_iff,union_subset_iff, *]⟩
  · exact ⟨none,true,false,by simp [base,insert_subset_iff,union_subset_iff, *]⟩
  · exact ⟨none,true,true,by simp [base,insert_subset_iff,union_subset_iff, *]⟩
  · exact ⟨some false,false,false,by simp [base,insert_subset_iff,union_subset_iff, *]⟩
  · exact ⟨some false,false,true,by simp [base,insert_subset_iff,union_subset_iff, *]⟩
  · exact ⟨some false,true,false,by simp [base,insert_subset_iff,union_subset_iff, *]⟩
  · exact ⟨some false,true,true,by simp [base,insert_subset_iff,union_subset_iff, *]⟩
  · exact ⟨some true,false,false,by simp [base,insert_subset_iff,union_subset_iff, *]⟩
  · exact ⟨some true,false,true,by simp [base,insert_subset_iff,union_subset_iff, *]⟩
  · exact ⟨some true,true,false,by simp [base,insert_subset_iff,union_subset_iff, *]⟩
  · exact ⟨some true,true,true,by simp [base,insert_subset_iff,union_subset_iff, *]⟩

theorem lower (h : ∀ a, 0 ≤ c a) (s : Finset Atom) (ok : generates s) :
    value c ≤ total c s := by
  obtain ⟨a,b,p,sub⟩ := fits s ok
  have f : min (c dual) (c convex + min (c upper) (c lip)) ≤ gPrice c a := by
    rcases a with _|(_|_)
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (add_le_add_left (min_le_left _ _) _)
    · exact (min_le_right _ _).trans (add_le_add_left (min_le_right _ _) _)
  have g : min (c native) (c proj + c scale) ≤ mPrice c b := by
    cases b
    · exact min_le_left _ _
    · exact min_le_right _ _
  have t : min (c resid) (c floor) ≤ pPrice c p := by
    cases p
    · exact min_le_left _ _
    · exact min_le_right _ _
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun a _ _ => h a))
  rw [← total,charge,value]
  linarith

theorem attain : ∃ s, generates s ∧ total c s = value c := by
  have f : ∃ a, gPrice c a = min (c dual) (c convex + min (c upper) (c lip)) := by
    rcases le_total (c dual) (c convex + min (c upper) (c lip)) with u|u
    · exact ⟨none,(min_eq_left u).symm⟩
    rw [min_eq_right u]
    rcases le_total (c upper) (c lip) with v|v
    · exact ⟨some false,by rw [min_eq_left v];rfl⟩
    · exact ⟨some true,by rw [min_eq_right v];rfl⟩
  have g : ∃ b, mPrice c b = min (c native) (c proj + c scale) := by
    rcases le_total (c native) (c proj + c scale) with u|u
    · exact ⟨false,(min_eq_left u).symm⟩
    · exact ⟨true,(min_eq_right u).symm⟩
  have t : ∃ p, pPrice c p = min (c resid) (c floor) := by
    rcases le_total (c resid) (c floor) with u|u
    · exact ⟨false,(min_eq_left u).symm⟩
    · exact ⟨true,(min_eq_right u).symm⟩
  obtain ⟨a,u⟩ := f
  obtain ⟨b,v⟩ := g
  obtain ⟨p,w⟩ := t
  exact ⟨_,solves a b p,by rw [charge,u,v,w,value]⟩

theorem five : (∃ s, generates s ∧ s.card = 5) ∧ ∀ s, generates s → 5 ≤ s.card := by
  refine ⟨⟨_,solves none false false,by decide⟩,?_⟩
  intro s ok
  have h := lower (fun _ => 1) (fun _ => zero_le_one) s ok
  norm_num [total,value] at h
  exact_mod_cast h
end
end FourContexts
