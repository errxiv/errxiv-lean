import WeakSpark
open Sparse Finset RangeCert
namespace WeakSpark
noncomputable section
variable {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (A : (I → ℝ) →L[ℝ] F) (k : ℕ)
theorem use (n : A ≠ 0) : ∃ i, A (basis i) ≠ 0 := by
  by_contra! h
  apply n
  ext x
  have d : ∑ i, x i • basis i = x := by
    ext j
    simp [basis,Finset.sum_apply,Pi.single_apply]
  calc A x = A (∑ i, x i • basis i) := congrArg A d.symm
       _ = 0 := by simp [map_sum,h]

theorem activate (n : A ≠ 0) (p : 2 ≤ k) (a : observed A k) : active A := by
  obtain ⟨j,v⟩ := use A n
  intro i u
  have ne : i ≠ j := fun e => v (e ▸ u)
  let x := basis i + basis j
  have t : supp x = {i,j} := by
    ext l
    by_cases h : l=i
    · subst l;simp [Sparse.mem,x,basis,Pi.single_apply,ne]
    · simp [Sparse.mem,x,basis,Pi.single_apply,h]
  have e : A x = A (basis j) := by simp [x,map_add,u]
  have b : (supp x).card = 2 := by rw [t];simp [ne]
  have c : supp (basis j) = {j} := by simpa using supportBasis j 1 one_ne_zero
  have m := a x (b ▸ p) (e.symm ▸ v) (basis j) e
  rw [b,c,card_singleton] at m
  omega

omit [DecidableEq I] in
theorem empty (z : A = 0) : observed A k := by
  intro x _ p
  exact (p (by simp [z])).elim

theorem classification : observed A k ↔ A = 0 ∨ k ≤ 1 ∨ limit A k := by
  constructor
  · intro a
    by_cases z : A = 0
    · exact .inl z
    by_cases p : k ≤ 1
    · exact .inr (.inl p)
    exact .inr (.inr (necessity _ _ (restore _ _ (activate A k z (by omega) a) a)))
  · rintro (z|p|e)
    · exact empty A k z
    · exact fun x b => raw A x (b.trans p)
    · exact remove _ _ ((criterion A k).mpr e)

theorem strong : SmallP.injective A k → limit A k := by
  intro h x z p
  exact ((SmallP.sparkRule A k).mpr h x z p).le

def proj : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
theorem edge : Function.Surjective proj ∧ observed proj 1 ∧
    ∃ x, proj x = 0 ∧ x ≠ 0 ∧ (supp x).card = 1 := by
  refine ⟨fun y => ⟨fun _ => y,rfl⟩,raw _,basis 1,?_,?_,?_⟩
  · change (basis (1:Fin 2)) 0 = 0
    simp [basis,Pi.single_apply]
  · intro h
    have z := congrFun h 1
    simp [basis] at z
  · have e : supp (basis (1:Fin 2)) = {1} :=
      by simpa using supportBasis (1:Fin 2) 1 one_ne_zero
    rw [e,card_singleton]

def dupLinear : (Fin 2 → ℝ) →ₗ[ℝ] ℝ where
  toFun x := x 0+x 1
  map_add' := by intros;simp;ring
  map_smul' := by intros;simp;ring
def dup := dupLinear.toContinuousLinearMap

theorem boundary : optimal dup 1 ∧ active dup ∧ shortest dup 1 ∧
    ¬rsp dup 1 ∧ ¬SmallP.injective dup 1 := by
  have e (x : Fin 2 → ℝ) : dup x = x 0 + x 1 := rfl
  have g : active dup := by intro i;fin_cases i <;> simp [basis,e,Pi.single_apply]
  have t : shortest dup 1 := restore _ _ g (raw _)
  have f : ¬SmallP.injective dup 1 := by
    intro h
    have p := (SmallP.sparkRule dup 1).mpr h (fun i => if i=0 then 1 else -1)
      (by change dup _ = _;norm_num [e]) (by intro v;have u := congrFun v 0;norm_num at u)
    have q := card_le_univ (supp (fun i : Fin 2 => if i=0 then (1:ℝ) else -1))
    simp at q
    omega
  refine ⟨?_,g,t,fun h => f (positiveRange _ _ h),f⟩
  intro x b y a
  have z : x 0 = 0 ∨ x 1 = 0 := by
    by_contra! bad
    have m : ({0,1}:Finset (Fin 2)) ⊆ supp x := by simp [insert_subset_iff,Sparse.mem,bad]
    have c := (card_le_card m).trans b
    norm_num at c
  rw [e,e] at a
  have u := abs_add_le (y 0) (y 1)
  rw [a] at u
  rcases z with p|p <;> simpa [cost,Fin.sum_univ_two,p] using u
end
end WeakSpark
