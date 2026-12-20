import RiskSharp
open Finset LocalCert DualRepair RangeCert WeakSpark Sparse Orders Noisy FibreTest Fused
open scoped RealInnerProductSpace
namespace PaperLab
noncomputable section
open CompleteEight

namespace Threshold

/-- The first two columns are orthogonal of length 1 / sqrt 2.
    The third column is chosen so the kernel contains (t,1-t,1). -/
def alpha := Real.sqrt (1/2)
theorem half : alpha^2 = 1/2 := Real.sq_sqrt (by norm_num)
theorem alphaNZ : alpha ≠ 0 := by intro e;have h := half;norm_num [e] at h
def N (t : ℝ) := Project.instrument (v t) 2 alpha

variable (t : ℝ)
theorem gramEntry (i j : Fin 3) (a₁ : i ∈ supp x) (a₂ : j ∈ supp x) :
    ⟪a (N t) i,a (N t) j⟫ = if j = i then 1/2 else 0 := by
  have h (k : Fin 3) (b : k ∈ supp x) : k ≠ 2 := by
    rintro rfl
    simp [size] at b
  rw [N,Project.innerCol _ _ _ _ _ (h j a₂),half]
  simp [Ne.symm (h i a₁)]
theorem gramSupport : onSupport (N t) x := by
  intro e
  refine ⟨(2:ℝ) • e,fun i hi => ?_,?_⟩
  · rw [W,inner_sum,sum_eq_single i]
    · rw [real_inner_smul_right,gramEntry _ _ _ hi hi]
      simp
      ring
    · intro j hj ne
      rw [real_inner_smul_right,gramEntry _ _ _ hi hj,if_neg ne,mul_zero]
    · exact fun n => (n hi).elim
  · rw [scaleNorm,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
theorem edgeCross (h : norm2 (supp x) (v t) = 2) : cross (N t) x := by
  intro i n
  have eq : i = 2 := by fin_cases i <;> simp [size] at *
  subst i
  have e (j : Fin 3) (hj : j ∈ supp x) :
      ⟪a (N t) 2,a (N t) j⟫ = ((-1/2:ℝ) • v t) j := by
    have ne : j ≠ 2 := by rintro rfl;simp [size] at hj
    rw [N,Project.innerCol _ _ _ _ _ ne,half]
    simp [ne]
    ring
  have f : norm2 (supp x) (fun j => ⟪a (N t) 2,a (N t) j⟫) =
      norm2 (supp x) ((-1/2:ℝ) • v t) := by
    unfold norm2 E
    congr 1
    exact sum_congr rfl fun i hi => congrArg (fun y : ℝ => y^2) (e i hi)
  rw [f,scaleNorm,h,abs_of_neg (by norm_num : (-1/2:ℝ) < 0)]
  norm_num

theorem gramEdge : ∃ t : ℝ, good (N t) x ∧ dual (N t) x 1 ∧ ¬ strictDual (N t) x ∧
    ∀ e q : ℝ, 0 ≤ e → 0 ≤ q → (near (N t) x e q ↔ 1 ≤ q+2*e) := by
  obtain ⟨t,a⟩ := coefficient 2 (by norm_num) (by norm_num)
  have l : line (N t) (v t) := Project.kernel _ 2 alpha (by rfl) alphaNZ
  have h : |slope x (v t)| = 1 := by norm_num [slope,x,v,sign,Fin.sum_univ_succ]
  have b : outside x (v t) = 1 := by norm_num [outside,x,v,Fin.sum_univ_succ]
  refine ⟨t,⟨gramSupport t,edgeCross t a⟩,?_,?_,fun e q he hq => ?_⟩
  · simp [l.localWeak x,h,b]
  · simp [l.localStrict x,h,b]
  · rw [l.fit x he hq,h,b,a,one_mul,add_comm]

def gramUniversal (e q : ℝ) := ∀ (I F : Type) [Fintype I] [DecidableEq I]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A : (I → ℝ) →L[ℝ] F) (y : I → ℝ),
    good A y → near A y e q → strictDual A y

theorem gramSharp (e q : ℝ) (he : 0 ≤ e) (hq : 0 ≤ q) :
    gramUniversal e q ↔ q + 2 * e < 1 := by
  refine ⟨fun all => ?_,fun bound _ _ _ _ _ _ A y g n => ?_⟩
  · by_contra! h
    obtain ⟨t,g,_,notUnique,fit⟩ := gramEdge
    exact notUnique (all _ _ (N t) x g ((fit e q he hq).mpr h))
  · exact guarantee A y n he hq (viaGram _ _ g) bound
end Threshold
end
end PaperLab
