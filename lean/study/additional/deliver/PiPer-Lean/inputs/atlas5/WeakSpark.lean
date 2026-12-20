import RangeCost
open Sparse Finset RangeCert
namespace WeakSpark
noncomputable section
variable {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (A : (I → ℝ) →L[ℝ] F) (k : ℕ)
def shortest := ∀ x, (supp x).card ≤ k → ∀ y, A x = A y → (supp x).card ≤ (supp y).card
def observed := ∀ x, (supp x).card ≤ k → A x ≠ 0 → ∀ y, A x = A y → (supp x).card ≤ (supp y).card
def limit := ∀ h, A h = 0 → h ≠ 0 → 2*k ≤ (supp h).card
def unequal := ∀ x y, (supp x).card ≤ k → (supp y).card < k → A x = A y → x = y
def active := ∀ i, A (basis i) ≠ 0

omit [DecidableEq I] in
theorem positive (x : I → ℝ) (p : x ≠ 0) : 0 < (supp x).card := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp p
  exact card_pos.mpr ⟨i,(Sparse.mem x _).mpr h⟩

theorem decompose (h : I → ℝ) (p : h ≠ 0) (b : (supp h).card < 2*k) :
    ∃ x y, (supp x).card ≤ k ∧ (supp y).card < (supp x).card ∧ x-y = h := by
  obtain ⟨S,sub,size⟩ := Finset.exists_subset_card_eq (min_le_right k (supp h).card)
  let x := fun i => if i ∈ S then h i else 0
  let y := fun i => if i ∈ S then 0 else -h i
  have sx : supp x = S := by
    ext i
    rw [Sparse.mem]
    by_cases hi : i ∈ S
    · simp [x,hi,(Sparse.mem h i).mp (sub hi)]
    · simp [x,hi]
  have sy : supp y ⊆ supp h \ S := by
    intro i hi
    have ne := (Sparse.mem y i).mp hi
    refine Finset.mem_sdiff.mpr ⟨(Sparse.mem h i).mpr ?_,fun hs => ne (if_pos hs)⟩
    intro z
    exact ne (by simp [y,z])
  have sz := Finset.card_sdiff_add_card_eq_card sub
  have nz := positive h p
  refine ⟨x,y,by rw [sx,size];omega,(card_le_card sy).trans_lt ?_,?_⟩
  · rw [sx];omega
  · ext i;by_cases hi : i ∈ S <;> simp [x,y,hi]

theorem necessity : shortest A k → limit A k := by
  intro a h z p
  by_contra! b
  obtain ⟨x,y,u,v,e⟩ := decompose k h p b
  exact (not_le.mpr v) (a x u y (sub_eq_zero.mp (by rw [← map_sub,e,z])))

theorem distinguish : limit A k → unequal A k := by
  intro a x y p q e
  by_contra n
  have b := a (x-y) (by rw [map_sub,e,sub_self]) (sub_ne_zero.mpr n)
  have sub : supp (x-y) ⊆ supp x ∪ supp y := by
    intro i hi
    by_contra bad
    simp only [Finset.mem_union,Sparse.mem,not_or,not_not] at bad
    exact (Sparse.mem _ i).mp hi (by simp [bad.1,bad.2])
  have bd := (card_le_card sub).trans (card_union_le _ _)
  omega

omit [DecidableEq I] in
theorem conclude : unequal A k → shortest A k := by
  intro a x b y e
  by_contra! v
  have eq := a x y b (v.trans_le b) e
  rw [eq] at v
  exact (lt_irrefl _ v)

theorem criterion : shortest A k ↔ limit A k :=
  ⟨necessity A k,fun h => conclude A k (distinguish A k h)⟩

omit [DecidableEq I] in
theorem remove : shortest A k → observed A k := fun h x b _ => h x b

theorem supportBasis (i : I) (t : ℝ) (p : t ≠ 0) : supp (t • basis i) = {i} := by
  ext j
  by_cases h : j=i <;> simp [Sparse.mem,basis,Pi.single_apply,h,p]

theorem exclude (a : active A) (o : observed A k) (x : I → ℝ)
    (b : (supp x).card ≤ k) (z : A x = 0) : x = 0 := by
  by_contra p
  obtain ⟨i,h⟩ := Function.ne_iff.mp p
  change x i ≠ 0 at h
  let y := x i • basis i
  have ne : A y ≠ 0 := by rw [show y = _ from rfl,map_smul];exact smul_ne_zero h (a i)
  have e : A (x+y) = A y := by rw [map_add,z,zero_add]
  have s : supp (x+y) = supp x := by
    ext j
    by_cases t : j=i
    · subst j
      simp [Sparse.mem,y,basis]
    · simp [Sparse.mem,y,basis,Pi.single_apply,t]
  have m := o (x+y) (s.symm ▸ b) (e.symm ▸ ne) y e
  rw [s,show supp y = {i} from supportBasis i _ h,card_singleton] at m
  have eq : supp x = {i} := (eq_of_subset_of_card_le
    (singleton_subset_iff.mpr ((Sparse.mem x i).mpr h)) (by simpa using m)).symm
  have xy : x = y := by
    ext j
    by_cases t : j=i
    · simp [y,basis,t]
    · have f : x j = 0 := not_not.mp (fun u => t (mem_singleton.mp (eq ▸ (Sparse.mem x j).mpr u)))
      simp [y,basis,Pi.single_apply,t,f]
  exact ne (xy ▸ z)

theorem restore (a : active A) : observed A k → shortest A k := by
  intro h x b y e
  by_cases v : A x = 0
  · rw [exclude A k a h x b v]
    simp [supp]
  · exact h x b v y e

omit [DecidableEq I] in
theorem raw : observed A 1 := by
  intro x b ne y e
  apply b.trans
  apply positive
  intro v
  apply ne
  rw [e,v,map_zero]
end
end WeakSpark
