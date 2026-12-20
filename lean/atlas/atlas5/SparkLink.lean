import CoherenceEdge
open RangeCert Finset Sparse
namespace WeakSpark
noncomputable section
variable {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (A : (I → ℝ) →L[ℝ] F) (k : ℕ)

theorem minimal : optimal A k → limit A k := by
  intro h x z p
  by_contra! q
  have u := (RangeCert.weak A k).mpr h x z
  have cap (s : Finset I) (b : s.card ≤ k) : 2*cost x s ≤ cost x univ := by
    linarith [u s b, RangeCert.split x s]
  have n := positive x p
  obtain ⟨s,sub,size⟩ := Finset.exists_subset_card_eq (min_le_right k (supp x).card)
  have sn : 0 < s.card := by omega
  obtain ⟨i,hi⟩ := card_pos.mp sn
  let t := supp x \ s
  have st : t.card < k := by
    have sz := Finset.card_sdiff_add_card_eq_card sub
    unfold t;omega
  have a : i ∉ t := fun m => (mem_sdiff.mp m).2 hi
  have b : (insert i t).card ≤ k := by rw [card_insert_of_not_mem a]; omega
  have e : cost x (insert i t) = |x i| + cost x t := sum_insert a
  have w : cost x t = cost x sᶜ := by
    apply Finset.sum_subset
    · intro j h';exact mem_compl.mpr (mem_sdiff.mp h').2
    · intro j v out
      have zero : x j = 0 := by
        exact not_not.mp (fun nz => out (mem_sdiff.mpr ⟨(Sparse.mem x j).mpr nz,mem_compl.mp v⟩))
      rw [zero,abs_zero]
  have r := abs_pos.mpr ((Sparse.mem x i).mp (sub hi))
  linarith [cap s (by omega),cap (insert i t) b,RangeCert.split x s]

def strictBox := ∀ s : Finset I, s.card ≤ k → ∀ c : I → ℝ, (∀ i ∈ s, |c i| ≤ 1) →
  ∃ w : F →ₗ[ℝ] ℝ, agrees A s c w ∧ ∀ i ∈ sᶜ, |w (A (basis i))| < 1

theorem singleton : rsp A k → RangeCert.uniform A k :=
  fun h => shared A k (strict A k h)
theorem anyValue : RangeCert.uniform A k → strictBox A k := by
  rintro ⟨_,_,a,t⟩ s b c q
  obtain ⟨w,e,d⟩ := t s b c q
  exact ⟨w,e,fun i hi => (d i hi).trans_lt a⟩
theorem recover : strictBox A k → rsp A k :=
  fun h s b c q => h s b c fun i hi => (q i hi).le

theorem hamming : shortest A k ↔ unequal A k :=
  ⟨fun h => distinguish A k (necessity A k h),conclude A k⟩

theorem nonzeroMeasure (n : A ≠ 0) (b : 2 ≤ k) : observed A k ↔ shortest A k :=
  ⟨fun h => restore A k (activate A k n b h) h,remove A k⟩

theorem toSparsest (h : rsp A k) :
    ∀ x, (supp x).card ≤ k → ∀ y, A x = A y → y ≠ x → (supp x).card < (supp y).card := by
  intro x b y e ne
  by_contra! le
  exact ne (positiveRange A k h y x (le.trans b) b e.symm)

theorem price (r : ℝ) (hr : 0 ≤ r) (u : r < 1) (h : signs A k r) : rsp A k :=
  off A k ⟨r,hr,u,full A k r hr (toRatio A k r h)⟩
end
end WeakSpark
