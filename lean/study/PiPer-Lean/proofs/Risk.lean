import JointRequired
open Finset LocalCert DualRepair RangeCert WeakSpark Sparse Orders Noisy FibreTest Fused
open scoped RealInnerProductSpace
namespace PaperLab
noncomputable section
open CompleteEight JointLocal JointLocal.Atom

variable {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] (M : (I → ℝ) →L[ℝ] F) (x : I → ℝ)

/-- Only directions capable of spoiling uniqueness need to be controlled.
    The reference is the signed slope, not the off-support mass. -/
def risk (L : ℝ) := ∀ h, M h = 0 → outside x h ≤ |slope x h| →
    norm2 (supp x) h ≤ L * |slope x h|

theorem tail (h : I → ℝ) : outside x h = ∑ i ∈ (supp x)ᶜ, |h i| := by
  rw [outside, ← sum_filter]
  congr 1
  ext i
  simp [Sparse.mem]

theorem split (h : I → ℝ) (z : M h = 0) (w : F →ₗ[ℝ] ℝ) :
    ∑ i ∈ supp x, h i * w (a M i) = - ∑ i ∈ (supp x)ᶜ, h i * w (a M i) := by
  rw [eq_neg_iff_add_eq_zero,sum_add_sum_compl]
  exact annihilate M h z w

theorem payTail (h : I → ℝ) (z : M h = 0) (w : F →ₗ[ℝ] ℝ) {q : ℝ}
    (cap : ∀ i ∉ supp x, |w (a M i)| ≤ q) :
    |∑ i ∈ supp x, h i * w (a M i)| ≤ outside x h * q := by
  rw [split M x h z w,abs_neg,tail,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (cap i (mem_compl.mp hi)) (abs_nonneg _)

theorem residual {e q : ℝ} (cert : near M x e q) (h : I → ℝ) (z : M h = 0) :
    |slope x h| ≤ norm2 (supp x) h * e + outside x h * q := by
  obtain ⟨w,err,cap⟩ := cert
  have sc : slope x h = ∑ i ∈ supp x, h i * sign (x i) := by
    rw [slope, ← sum_subset (subset_univ (supp x)) (f := fun i => sign (x i) * h i)]
    · exact sum_congr rfl fun i _ => mul_comm _ _
    · intro j _ hj
      simp [Sparse.mem] at hj
      simp [hj,sign]
  let d := fun i => sign (x i) - w (a M i)
  have eq : slope x h = (∑ i ∈ supp x, h i * d i) + ∑ i ∈ supp x, h i * w (a M i) := by
    rw [sc,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold d;ring
  rw [eq]
  exact (abs_add_le _ _).trans (add_le_add
    ((cs _ h d).trans (mul_le_mul_of_nonneg_left err (Noisy.nonneg _ _))) (payTail M x h z w cap))

theorem zero (h : I → ℝ) (a : norm2 (supp x) h ≤ 0) (b : outside x h ≤ 0) : h = 0 := by
  rw [norm2, Real.sqrt_le_iff] at a
  rw [tail] at b
  ext i
  by_cases hi : i ∈ supp x
  · have d := single_le_sum (f:=fun j => (h j)^2) (fun j _ => sq_nonneg _) hi
    have e : E h (supp x) ≤ 0 := by simpa using a.2
    exact sq_eq_zero_iff.mp (le_antisymm (d.trans e) (sq_nonneg _))
  · have d := single_le_sum (f:=fun j => |h j|) (fun j _ => abs_nonneg _) (mem_compl.mpr hi)
    exact abs_nonpos_iff.mp (d.trans b)

theorem guarantee {e q L : ℝ} (cert : near M x e q) (he : 0 ≤ e) (hq : 0 ≤ q)
    (control : risk M x L) (gap : q + L * e < 1) : strictDual M x := by
  rw [← LocalCert.fixed,FibreTest.strict]
  intro h z ne
  change M h = 0 at z
  by_contra! bad
  have r := control h z bad
  have s : 0 < |slope x h| := by
    refine lt_of_le_of_ne (abs_nonneg _) ?_
    intro f
    rw [← f,mul_zero] at r
    exact ne (zero x h r (bad.trans f.ge))
  have t := (residual M x cert h z).trans
    (add_le_add (mul_le_mul_of_nonneg_right r he) (mul_le_mul_of_nonneg_right bad hq))
  nlinarith [mul_lt_mul_of_pos_left gap s]

end
end PaperLab
