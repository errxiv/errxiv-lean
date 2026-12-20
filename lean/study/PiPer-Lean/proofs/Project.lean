import KernelLine
open Finset LocalCert DualRepair RangeCert WeakSpark Sparse Orders Noisy FibreTest Fused
open scoped RealInnerProductSpace
namespace PaperLab
noncomputable section
open CompleteEight

namespace Project
variable {I : Type} [Fintype I] [DecidableEq I] (v : I → ℝ) (p : I) (s : ℝ)
def readout : (I → ℝ) →ₗ[ℝ] EuclideanSpace ℝ I where
  toFun u := (WithLp.equiv 2 (I → ℝ)).symm (fun i => s * (u i - u p * v i))
  map_add' u w := by ext i; simp;ring
  map_smul' c u := by ext i; simp;ring
def instrument := (readout v p s).toContinuousLinearMap

omit [DecidableEq I] in
theorem eval (x : I → ℝ) (i : I) : instrument v p s x i = s * (x i - x p * v i) := rfl

omit [DecidableEq I] in
theorem kernel (h : v p = 1) (nz : s ≠ 0) : line (instrument v p s) v := by
  refine ⟨?_,?_,fun u z => ⟨u p,?_⟩⟩
  · intro e
    simp [e] at h
  · ext i
    simp [eval,h]
  · ext i
    have e := congrArg (fun y : EuclideanSpace ℝ I => y i) z
    change s * (u i - u p * v i) = 0 at e
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left nz)

theorem innerCol (i j : I) (ne : j ≠ p) :
    ⟪a (instrument v p s) i,a (instrument v p s) j⟫ =
      s^2 * ((if j = i then 1 else 0) - (if p = i then 1 else 0) * v j) := by
  rw [a,a,PiLp.inner_apply,sum_eq_single j]
  · simp [eval,basis,Pi.single_apply,Ne.symm ne]
    ring
  · intro k _ diff
    simp [eval,basis,Pi.single_apply,Ne.symm ne,diff]
  · simp

variable (x : I → ℝ) {j : I}
theorem onOne (ne : j ≠ p) (size : supp x = {j}) :
    onSupport (instrument v p s) x ↔ 1 ≤ 2*s^2 := by
  have e : ⟪a (instrument v p s) j,a (instrument v p s) j⟫ = s^2 := by
    simp [innerCol v p s j j ne,Ne.symm ne]
  constructor
  · intro g
    obtain ⟨u,r,b⟩ := g (fun _ => 1)
    have f := r j (by simp [size])
    simp only [size,W,sum_singleton,real_inner_smul_right,e] at f
    simp [size,norm2,E,Real.sqrt_sq_eq_abs] at b
    nlinarith [le_trans (le_abs_self _) b,sq_nonneg s]
  · intro g r
    have pos : 0 < s^2 := by linarith
    refine ⟨fun i => r i / s^2,?_,?_⟩
    · intro i hi
      rw [size,mem_singleton] at hi
      subst i
      simp only [size,W,sum_singleton,real_inner_smul_right,e]
      exact div_mul_cancel₀ _ pos.ne'
    · simp only [size,norm2,E,sum_singleton,Real.sqrt_sq_eq_abs,abs_div,abs_of_pos pos]
      rw [div_le_iff₀ pos]
      nlinarith [mul_le_mul_of_nonneg_left g (abs_nonneg (r j))]

theorem offOne (ne : j ≠ p) (size : supp x = {j}) :
    cross (instrument v p s) x ↔ s^2 * |v j| ≤ 1 := by
  refine ⟨fun g => ?_,fun g i hi => ?_⟩
  · have h := g p (by simp [size,Ne.symm ne])
    simp only [norm2,E,size,sum_singleton,innerCol v p s p j ne] at h
    simpa [Real.sqrt_sq_eq_abs,ne,abs_mul,abs_of_nonneg (sq_nonneg s)] using h
  · rw [size,mem_singleton] at hi
    by_cases t : p = i
    · subst i
      simp only [norm2,E,size,sum_singleton,innerCol v p s p j ne]
      simpa [Real.sqrt_sq_eq_abs,ne,abs_mul,abs_of_nonneg (sq_nonneg s)] using g
    · simp only [norm2,E,size,sum_singleton,innerCol v p s i j ne]
      simp [Ne.symm hi,t]

theorem gramOne (ne : j ≠ p) (size : supp x = {j}) :
    good (instrument v p s) x ↔ 1 ≤ 2*s^2 ∧ s^2 * |v j| ≤ 1 :=
  and_congr (onOne v p s x ne size) (offOne v p s x ne size)
end Project
end
end PaperLab
