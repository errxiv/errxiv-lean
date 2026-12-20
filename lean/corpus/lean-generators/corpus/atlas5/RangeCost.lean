import RangeReturn
open Finset SmallP
namespace RangeCert
noncomputable section
variable {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (A : (I → ℝ) →L[ℝ] F) (k : ℕ) (r : ℝ)

def compare := ∀ s : Finset I, s.card ≤ k → ∀ x, (∀ i ∈ sᶜ, x i = 0) →
  ∀ y, A y = A x → cost x s ≤ cost y s + r * cost y sᶜ

def optimal := ∀ x, (Sparse.supp x).card ≤ k → ∀ y, A y = A x →
    cost x univ ≤ cost y univ

theorem weighted : ratio A k r ↔ compare A k r := by
  constructor
  · intro h s b x a y e
    have u := h (y-x) (by rw [map_sub,e,sub_self]) s b
    have t : cost (y-x) sᶜ = cost y sᶜ := sum_congr rfl
      (fun i hi => by rw [Pi.sub_apply,a i hi,sub_zero])
    rw [t] at u
    apply le_trans _ (add_le_add_left u _)
    unfold cost
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    simpa using abs_sub (y i) (y i-x i)
  · intro h x z s b
    let u := fun i => if i ∈ s then -x i else 0
    let v := fun i => if i ∈ s then 0 else x i
    have same : v-u = x := by ext i;by_cases m : i ∈ s <;> simp [u,v,m]
    have a := h s b u (fun i hi => by simp [u,mem_compl.mp hi]) v
      (sub_eq_zero.mp (by rw [← map_sub,same,z]))
    have l : cost u s = cost x s := sum_congr rfl (fun i hi => by simp [u,hi])
    have m : cost v s = 0 := sum_eq_zero (fun i hi => by simp [v,hi])
    have n : cost v sᶜ = cost x sᶜ := sum_congr rfl (fun i hi => by simp [v,mem_compl.mp hi])
    rwa [l,m,n,zero_add] at a

theorem split (x : I → ℝ) (s : Finset I) : cost x s + cost x sᶜ = cost x univ :=
  sum_add_sum_compl _ _

theorem weak : ratio A k 1 ↔ optimal A k := by
  rw [weighted]
  constructor
  · intro h x b y e
    have z (i : I) (hi : i ∈ (Sparse.supp x)ᶜ) : x i = 0 := by
      by_contra ne
      exact mem_compl.mp hi ((Sparse.mem x i).mpr ne)
    have t := h _ b x z y e
    have c : cost x (Sparse.supp x)ᶜ = 0 :=
      sum_eq_zero (fun i hi => by rw [z i hi,abs_zero])
    linarith [split x (Sparse.supp x),split y (Sparse.supp x)]
  · intro h s b x a y e
    have t : Sparse.supp x ⊆ s := by
      intro i hi
      by_contra n
      exact (Sparse.mem x i).mp hi (a i (mem_compl.mpr n))
    have c : cost x sᶜ = 0 := sum_eq_zero (fun i hi => by rw [a i hi,abs_zero])
    rw [one_mul,split,← add_zero (cost x s),← c,split]
    exact h x ((card_le_card t).trans b) y e

theorem weakSigns : optimal A k ↔ signs A k 1 :=
  (weak A k).symm.trans (equivalent A k 1 zero_le_one)
theorem lower : rsp A k → optimal A k := by
  intro h
  apply (weakSigns A k).mpr
  intro s b c e
  obtain ⟨w,p,a⟩ := h s b c e
  exact ⟨w,p,fun i hi => (a i hi).le⟩

theorem positiveRange : rsp A k → SmallP.injective A k :=
  fun h => SmallP.returnRule A k ((allSigns A k).mpr h)
end
end RangeCert
