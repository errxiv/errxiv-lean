import WeakSpark
open Finset
namespace JointSupport
noncomputable section
variable {I F J K : Type} [Fintype I] [AddCommGroup F] [Module ℝ F]
variable (A : (I → ℝ) →ₗ[ℝ] F) (k : ℕ) (y : J → F)
def axis (s : Finset I) : Submodule ℝ (I → ℝ) where
  carrier := {x | ∀ i ∉ s, x i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x z a b i h
    simp [a i h,b i h]
  smul_mem' := by
    intro c x a i h
    simp [a i h]
def row (x : J → I → ℝ) : Finset I := by
  classical
  exact univ.filter (fun i => ∃ j, x j i ≠ 0)
def data := Submodule.span ℝ (Set.range y)
def fits (W : Submodule ℝ F) (s : Finset I) :=
  s.card ≤ k ∧ W ≤ (axis s).map A
def solves (x : J → I → ℝ) := (row x).card ≤ k ∧ ∀ j, A (x j) = y j
def unique := ∃! x, solves A k y x
def test (W : Submodule ℝ F) :=
  (∃ s, fits A k W s ∧ ∀ t, fits A k W t → s ⊆ t) ∧
  ∀ s, fits A k W s → Set.InjOn A (axis s : Set (I → ℝ))

theorem row_le (x : J → I → ℝ) (s : Finset I) :
    row x ⊆ s ↔ ∀ j, x j ∈ axis s := by
  classical
  constructor
  · intro h j i hi
    by_contra ne
    exact hi (h (mem_filter.mpr ⟨mem_univ i,j,ne⟩))
  · intro h i hi
    obtain ⟨j,hj⟩ := (mem_filter.mp hi).2
    by_contra b
    exact hj (h j i b)

theorem fit_iff (s : Finset I) :
    fits A k (data y) s ↔ s.card ≤ k ∧ ∃ x, solves A k y x ∧ row x ⊆ s := by
  constructor
  · rintro ⟨limit,inc⟩
    have h (j : J) : ∃ a ∈ axis s, A a = y j :=
      inc (Submodule.subset_span (Set.mem_range_self j))
    choose x ax eq using h
    have u := (row_le x s).mpr ax
    exact ⟨limit,x,⟨(card_le_card u).trans limit,eq⟩,u⟩
  · rintro ⟨limit,x,⟨_,eq⟩,u⟩
    refine ⟨limit,Submodule.span_le.mpr ?_⟩
    rintro _ ⟨j,rfl⟩
    exact ⟨x j,(row_le x s).mp u j,eq j⟩

theorem least {x : J → I → ℝ} (sol : solves A k y x)
    (u : ∀ z, solves A k y z → z = x) :
    fits A k (data y) (row x) ∧ ∀ s, fits A k (data y) s → row x ⊆ s := by
  refine ⟨(fit_iff A k y _).mpr ⟨sol.1,x,sol,Subset.rfl⟩,?_⟩
  intro s h
  obtain ⟨_,z,hz,sub⟩ := (fit_iff A k y s).mp h
  exact u z hz ▸ sub

theorem necessary [Nonempty J] : unique A k y → test A k (data y) := by
  rintro ⟨x,hx,h⟩
  have m := least A k y hx h
  refine ⟨⟨row x,m⟩,?_⟩
  intro s good a ha b hb eq
  let z := fun j => x j + (a-b)
  have sub : row z ⊆ s := (row_le z s).mpr fun j =>
    (axis s).add_mem ((row_le x s).mp (m.2 s good) j) ((axis s).sub_mem ha hb)
  have sol : solves A k y z := by
    refine ⟨(card_le_card sub).trans good.1,?_⟩
    intro j
    simp [z,eq,hx.2 j]
  obtain ⟨j⟩ := ‹Nonempty J›
  have e : x j + (a-b) = x j := congrFun (h z sol) j
  exact sub_eq_zero.mp (add_left_cancel (e.trans (add_zero _).symm))

theorem sufficient : test A k (data y) → unique A k y := by
  rintro ⟨⟨s,ok,small⟩,inj⟩
  obtain ⟨_,x,hx,sub⟩ := (fit_iff A k y s).mp ok
  refine ⟨x,hx,?_⟩
  intro z hz
  have f := (fit_iff A k y (row z)).mpr ⟨hz.1,z,hz,Subset.rfl⟩
  funext j
  exact inj _ f ((row_le z _).mp Subset.rfl j)
    ((row_le x _).mp (Subset.trans sub (small _ f)) j) ((hz.2 j).trans (hx.2 j).symm)

theorem transfer [Nonempty J] (v : K → F) (same : data y = data v) :
    unique A k y → unique A k v := by
  intro h
  apply sufficient
  rw [← same]
  exact necessary A k y h

def uniqueAt (s : Finset I) :=
  ∃ x, solves A k y x ∧ (∀ z, solves A k y z → z = x) ∧ row x = s

theorem supportPort [Nonempty J] (v : K → F) (same : data y = data v) (s : Finset I) :
    uniqueAt A k y s → uniqueAt A k v s := by
  rintro ⟨x,hx,ux,rfl⟩
  obtain ⟨z,hz,uz⟩ := transfer A k y v same ⟨x,hx,ux⟩
  have u := least A k y hx ux
  have w := least A k v hz uz
  rw [same] at u
  exact ⟨z,hz,uz,Subset.antisymm (w.2 _ u.1) (u.2 _ w.1)⟩

theorem supportEq [Nonempty J] [Nonempty K] (v : K → F) (same : data y = data v) (s : Finset I) :
    uniqueAt A k y s ↔ uniqueAt A k v s :=
  ⟨supportPort A k y v same s,supportPort A k v y same.symm s⟩

def determined (s : Finset I) (W : Submodule ℝ F) :=
  test A k W ∧ fits A k W s ∧ ∀ t, fits A k W t → s ⊆ t

theorem readback [Nonempty J] (s : Finset I) :
    uniqueAt A k y s ↔ determined A k s (data y) := by
  constructor
  · rintro ⟨x,hx,u,rfl⟩
    exact ⟨necessary A k y ⟨x,hx,u⟩,least A k y hx u⟩
  · rintro ⟨t,a,b⟩
    obtain ⟨x,hx,u⟩ := sufficient A k y t
    have h := least A k y hx u
    exact ⟨x,hx,u,Subset.antisymm (h.2 _ a) (b _ h.1)⟩

theorem emptyFailure :
    let A : (Unit → ℝ) →ₗ[ℝ] ℝ := 0
    let y : Empty → ℝ := 0
    let v : Unit → ℝ := 0
    data y = data v ∧ unique A 1 y ∧ ¬ unique A 1 v := by
  intro A y v
  constructor
  · have w {L : Type} : data (0 : L → ℝ) = ⊥ := by
      apply eq_bot_iff.mpr
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact Submodule.zero_mem _
    exact w.trans w.symm
  constructor
  · refine ⟨0,⟨?_,fun j => nomatch j⟩,fun z _ => funext fun j => nomatch j⟩
    exact (card_le_univ _).trans (by simp)
  · rintro ⟨x,_,u⟩
    have yes (z : Unit → Unit → ℝ) : solves A 1 v z :=
      ⟨(card_le_univ _).trans (by simp),fun _ => rfl⟩
    have e := (u 0 (yes 0)).trans (u 1 (yes 1)).symm
    exact zero_ne_one (congrFun (congrFun e ()) ())


def shared (v : K → F) := ∃ s, uniqueAt A k y s ∧ uniqueAt A k v s

theorem together [Nonempty J] (v : K → F) (same : data y = data v) :
    unique A k y → shared A k y v := by
  rintro ⟨x,h,u⟩
  have q : uniqueAt A k y (row x) := ⟨x,h,u,rfl⟩
  exact ⟨row x,q,supportPort A k y v same _ q⟩

theorem extract (v : K → F) : shared A k y v → unique A k v := by
  rintro ⟨_,_,x,h,u,_⟩
  exact ⟨x,h,u⟩

end
end JointSupport
