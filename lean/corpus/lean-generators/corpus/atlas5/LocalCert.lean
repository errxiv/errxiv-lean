import SignedTest
import RangeReturn
open FibreTest Fused Finset RangeCert
namespace LocalCert
noncomputable section
variable {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : (I → ℝ) →L[ℝ] F) (x : I → ℝ) (r : ℝ)

def bound := ∀ h, A h = 0 → |slope x h| ≤ r * outside x h
def free := ∀ h, A h = 0 → outside x h = 0 → h = 0
def dual := ∃ w : F →ₗ[ℝ] ℝ, ∀ i,
  (x i ≠ 0 → w (A (basis i)) = sign (x i)) ∧ (x i = 0 → |w (A (basis i))| ≤ r)
def strictDual := free A x ∧ ∃ q, 0 ≤ q ∧ q < 1 ∧ dual A x q
def room := free A x ∧ ∃ q, 0 ≤ q ∧ q < 1 ∧ bound A x q

omit [DecidableEq I] in
theorem nonneg (h : I → ℝ) : 0 ≤ outside x h :=
  sum_nonneg fun i _ => by split <;> simp

theorem extend (p : 0 ≤ r) (a : bound A x r) : dual A x r := by
  let u := signedSum univ (fun i => sign (x i))
  let f := u.toPMap (LinearMap.ker A.toLinearMap)
  let N := fun z => r * outside x z
  have hm (t : ℝ) (h : 0 < t) (z : I → ℝ) : N (t • z) = t * N z := by
    unfold N outside
    rw [mul_left_comm t r]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    by_cases e : x i = 0 <;> simp [e,abs_mul,abs_of_pos h]
  have ha (v z : I → ℝ) : N (v+z) ≤ N v + N z := by
    unfold N outside
    rw [← mul_add,← sum_add_distrib]
    apply mul_le_mul_of_nonneg_left _ p
    apply sum_le_sum
    intro i _
    by_cases e : x i = 0
    · simpa [e] using abs_add_le (v i) (z i)
    · simp [e]
  have hf (z : f.domain) : f z ≤ N z :=
    (le_abs_self (slope x z)).trans (a z z.property)
  obtain ⟨g,eq,le⟩ := exists_extension_of_le_sublinear f N hm ha hf
  have cap (z : I → ℝ) : |g z| ≤ N z := by
    refine abs_le.mpr ⟨?_,le z⟩
    have b := le (-z)
    simp only [map_neg,N,(FibreTest.neg x z).2] at b
    exact neg_le.mp b
  obtain ⟨w,t⟩ := factor A (u-g) (fun z hz => sub_eq_zero.mpr (eq ⟨z,hz⟩).symm)
  refine ⟨w,fun i => ?_⟩
  have e : u (basis i) = sign (x i) := by simp [u,signedSum,basis,Pi.single_apply]
  have o : outside x (basis i) = if x i = 0 then 1 else 0 := by
    unfold outside
    rw [sum_eq_single i]
    · simp [basis]
    · intro j _ n; simp [basis,Pi.single_apply,n]
    · simp
  have a0 := cap (basis i)
  unfold N at a0
  rw [o] at a0
  rw [t,LinearMap.sub_apply,e]
  constructor
  · intro h
    simp [h] at a0
    simp [a0]
  · intro h
    simpa [h,sign] using a0

theorem reduce (d : dual A x r) : bound A x r := by
  obtain ⟨w,v⟩ := d
  intro h z
  have e : ∑ i, h i • basis i = h := by
    ext j
    simp [basis,sum_apply,Pi.single_apply]
  have t := congrArg w (congrArg A e)
  simp only [map_sum,map_smul,z,map_zero,smul_eq_mul] at t
  unfold slope outside
  conv_lhs => rw [← sub_zero (∑ i, _),← t,← sum_sub_distrib]
  rw [mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  by_cases a : x i = 0
  · simpa [a,sign,abs_mul,mul_comm r] using
      mul_le_mul_of_nonneg_left ((v i).2 a) (abs_nonneg (h i))
  · simp [a,(v i).1 a,mul_comm]
end
end LocalCert
