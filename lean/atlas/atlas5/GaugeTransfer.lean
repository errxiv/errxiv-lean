import GaugeLaw
open Finset RangeCert
namespace GaugeLaw
noncomputable section
variable {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (A : (I → ℝ) →L[ℝ] F) (k : ℕ) (r : ℝ)

def allRatio := ∀ f, Good f → ∀ x, A x = 0 → ∀ s : Finset I, s.card ≤ k →
    mass f x s ≤ r * mass f x sᶜ
def allCost := ∀ f, Good f → ∀ s : Finset I, s.card ≤ k → ∀ x, (∀ i ∈ sᶜ, x i = 0) →
    ∀ y, A y = A x → mass f x s ≤ mass f y s + r * mass f y sᶜ
def allOptimal := ∀ f, Good f → ∀ x, (Sparse.supp x).card ≤ k → ∀ y, A y = A x →
    mass f x univ ≤ mass f y univ
def allUnique := ∀ f, Good f → ∀ x, (Sparse.supp x).card ≤ k → ∀ y, A y = A x →
    y ≠ x → mass f x univ < mass f y univ
def allBudget := ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ allCost A k b

theorem universal (p : 0 ≤ r) : ratio A k r → allRatio A k r := by
  intro h f g x z t b
  obtain ⟨s,e,m⟩ := Hard.existsLargest x t.card (card_le_univ _)
  have lt := select g x s m t e.ge
  have rt : mass f x sᶜ ≤ mass f x tᶜ := by
    have u (v : Finset I) : mass f x v + mass f x vᶜ = mass f x univ :=
      sum_add_sum_compl _ _
    linarith [u t,u s]
  exact lt.trans ((tilt g x s m (h x z s (e.trans_le b))).trans (mul_le_mul_of_nonneg_left rt p))

theorem recover : allRatio A k r → allCost A k r := by
  intro h f g s b x o y e
  have a := h f g (y-x) (by rw [map_sub,e,sub_self]) s b
  have t : mass f (y-x) sᶜ = mass f y sᶜ := sum_congr rfl
    (fun i hi => by rw [Pi.sub_apply,o i hi,sub_zero])
  rw [t] at a
  apply le_trans _ (add_le_add_left a _)
  unfold mass
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => g.back (x i) (y i)

theorem returnCost : allCost A k r → ratio A k r := fun h =>
  (weighted A k r).mpr (h id linear)

theorem rule (p : 0 ≤ r) : ratio A k r ↔ allCost A k r :=
  ⟨fun h => recover A k r (universal A k r p h),returnCost A k r⟩

theorem ties : optimal A k ↔ allOptimal A k := by
  refine ⟨?_,fun h => h id linear⟩
  intro h f g x b y e
  have z (i : I) (hi : i ∈ (Sparse.supp x)ᶜ) : x i = 0 := by
    by_contra ne
    exact mem_compl.mp hi ((Sparse.mem x i).mpr ne)
  have t := (rule A k 1 zero_le_one).mp ((weak A k).mpr h) f g _ b x z y e
  have c : mass f x (Sparse.supp x)ᶜ = 0 :=
    sum_eq_zero (fun i hi => by rw [z i hi,abs_zero,g.zero])
  have u (v : I → ℝ) : mass f v (Sparse.supp x) + mass f v (Sparse.supp x)ᶜ = mass f v univ :=
    sum_add_sum_compl _ _
  linarith [u x,u y]

theorem budget : rsp A k → allBudget A k := by
  intro h
  obtain ⟨b,p,q,u⟩ := shared A k (strict A k h)
  exact ⟨b,p,q,(rule A k b p).mp ((box A k b p).mpr u)⟩

theorem force : allBudget A k → allUnique A k := by
  rintro ⟨b,p,q,h⟩ f g x size y eq ne
  let s := Sparse.supp x
  have z (i : I) (hi : i ∈ sᶜ) : x i = 0 := by
    by_contra nz
    exact mem_compl.mp hi ((Sparse.mem x i).mpr nz)
  have t := h f g s size x z y eq
  have c : mass f x sᶜ = 0 := sum_eq_zero fun i hi => by rw [z i hi,abs_zero,g.zero]
  have out : ∃ i ∈ sᶜ, y i ≠ 0 := by
    by_contra! no
    have u := returnCost A k b h (y-x) (by rw [map_sub,eq,sub_self]) s size
    have a : cost (y-x) sᶜ = 0 := sum_eq_zero fun i hi => by
      simp [no i hi,z i hi]
    have d : cost (y-x) univ = 0 := by
      rw [← RangeCert.split (y-x) s,a,add_zero]
      rw [a,mul_zero] at u
      exact le_antisymm u (sum_nonneg fun _ _ => abs_nonneg _)
    apply ne
    apply sub_eq_zero.mp
    ext i
    exact abs_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg ((y-x) j))).mp d i (mem_univ _))
  obtain ⟨i,hi,nz⟩ := out
  have w : 0 < mass f y sᶜ :=
    sum_pos' (fun _ _ => g.nonneg (abs_nonneg _)) ⟨i,hi,g.positive (abs_pos.mpr nz)⟩
  have u (v : I → ℝ) : mass f v s + mass f v sᶜ = mass f v univ := sum_add_sum_compl _ _
  linarith [u x,u y,mul_lt_mul_of_pos_right q w]

theorem extract : allUnique A k → rsp A k := by
  intro h
  apply (allSigns A k).mp
  intro x p y e ne
  have t := h id linear x p y e ne
  simpa [SmallP.mass,mass] using t
end
end GaugeLaw
