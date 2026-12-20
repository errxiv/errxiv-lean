import RangeCert
open Finset SmallP
namespace RangeCert
noncomputable section
variable {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (A : (I → ℝ) →L[ℝ] F) (k : ℕ) (r : ℝ)

def choose (x : I → ℝ) (i : I) : ℝ := if x i < 0 then -1 else 1
omit [Fintype I] [DecidableEq I] in
theorem valid (x : I → ℝ) (i : I) : |choose x i| = 1 := by
  unfold choose
  split <;> norm_num

theorem opposite (x : I → ℝ) (z : A x = 0) (s : Finset I) (w : F →ₗ[ℝ] ℝ)
    (e : agrees A s (choose x) w) :
    cost x s = ∑ i ∈ sᶜ, -(x i * w (A (basis i))) := by
  have d : ∑ i, x i • basis i = x := by
    ext j
    simp [basis,Finset.sum_apply,Pi.single_apply]
  have t := congrArg w (congrArg A d)
  simp only [map_sum,map_smul,z,map_zero,smul_eq_mul] at t
  rw [← sum_add_sum_compl s] at t
  rw [sum_neg_distrib,← eq_neg_of_add_eq_zero_left t]
  apply sum_congr rfl
  intro i hi
  rw [e i hi]
  unfold choose
  split
  · rename_i a
    rw [abs_of_neg a];ring
  · rename_i a
    rw [abs_of_nonneg (not_lt.mp a),mul_one]

theorem vertices : cube A k r → signs A k r :=
  fun h s b c a => h s b c fun i hi => (a i hi).le

theorem toRatio : signs A k r → ratio A k r := by
  intro a x z s b
  obtain ⟨w,e,q⟩ := a s b (choose x) (fun i _ => valid x i)
  rw [opposite A x z s w e,cost,mul_sum]
  apply sum_le_sum
  intro i hi
  apply (neg_le_abs _).trans
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (q i hi) (abs_nonneg _)

theorem equivalent (p : 0 ≤ r) : ratio A k r ↔ signs A k r :=
  ⟨fun h => vertices A k r (full A k r p h),toRatio A k r⟩
theorem box (p : 0 ≤ r) : ratio A k r ↔ cube A k r :=
  ⟨full A k r p,fun h => toRatio A k r (vertices A k r h)⟩

omit [Fintype I] [DecidableEq I] in
theorem massCost (x : I → ℝ) (s : Finset I) : mass 1 x s = cost x s := by
  simp [cost,mass]

theorem strict : rsp A k → SmallP.null A k 1 := by
  intro a x z ne s b
  obtain ⟨w,e,q⟩ := a s b (choose x) (fun i _ => valid x i)
  rw [massCost,massCost,opposite A x z s w e,cost]
  have o : ∃ i ∈ sᶜ, x i ≠ 0 := by
    by_contra! bad
    have t := opposite A x z s w e
    have u : cost x s = 0 := t.trans (sum_eq_zero fun i hi => by rw [bad i hi,zero_mul,neg_zero])
    have v : cost x sᶜ = 0 := sum_eq_zero fun i hi => by rw [bad i hi,abs_zero]
    have h := Capacity.split 1 x s
    rw [massCost,massCost,u,v] at h
    linarith [Capacity.positive 1 x ne]
  apply Finset.sum_lt_sum
  · intro i hi
    apply (neg_le_abs _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (q i hi).le
  · obtain ⟨i,hi,v⟩ := o
    refine ⟨i,hi,(neg_le_abs _).trans_lt ?_⟩
    rw [abs_mul]
    exact mul_lt_of_lt_one_right (abs_pos.mpr v) (q i hi)

def uniform := ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ cube A k b

theorem shared : SmallP.null A k 1 → uniform A k := by
  intro a
  obtain ⟨C,h,v⟩ := Capacity.safeRule A k 1
    (Capacity.uniform A k 1 one_pos ((Capacity.halfRule A k 1).mp a))
  have p : 0 < C := one_pos.trans h
  refine ⟨C⁻¹,(inv_pos.mpr p).le,inv_lt_one_of_one_lt₀ h,full A k _ (inv_pos.mpr p).le ?_⟩
  intro x z s b
  rw [le_inv_mul_iff₀ p,← massCost,← massCost]
  exact v x z s b

theorem off : uniform A k → rsp A k := by
  rintro ⟨r,_,h,a⟩ s b c v
  obtain ⟨w,e,u⟩ := vertices A k r a s b c v
  exact ⟨w,e,fun i hi => (u i hi).trans_lt h⟩

theorem rangeIff : SmallP.null A k 1 ↔ rsp A k :=
  ⟨fun h => off A k (shared A k h), strict A k⟩

theorem allSigns : SmallP.exactP A k 1 ↔ rsp A k :=
  (nullClassification A k one_pos le_rfl).trans (rangeIff A k)
end
end RangeCert
