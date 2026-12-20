import LaplaceMass
open Set MeasureTheory Real
namespace LaplaceGap
noncomputable section
def eps : ℝ := 1/1000000
def scale : ℝ := 1000000
def coeff : ℝ := 300000
def denom := scale * eps * √(2 * π * |second 0|) * (1 - coeff*eps^2/2)
def sOne (j : ℕ) := exp (scale * second 0 * coeff * eps^j / 6)
def sTwo := 2 / denom
def rhs (j : ℕ) := (∫ x, bell x) * (sOne j + sTwo)
theorem atZero : second 0 = 1 := by norm_num [second,radius]
theorem conditions :
    ConvexOn ℝ domain psi ∧ ContDiff ℝ 2 psi ∧ 0 ∈ interior domain ∧
    IsMinOn psi domain 0 ∧ 0 < eps ∧ Ioo (-eps) eps ⊆ domain ∧
    0 < deriv (deriv psi) 0 ∧
    (∀ x ∈ Ioo (-eps) eps, |deriv (deriv psi) x - deriv (deriv psi) 0| ≤
       coeff * |deriv (deriv psi) 0| * |x|) ∧
    0 < 1 - coeff*eps/2 ∧ 0 < 1 - coeff*eps^2/2 ∧
    (∀ x, psi 0 + deriv (deriv psi) 0 * (x-0)^2/2 = x^2/2) := by
  have q : deriv (deriv psi) = second := by
    rw [show deriv psi = slope from funext fun x => (first x).deriv]
    exact funext fun x => (next x).deriv
  rw [q]
  refine ⟨convex.subset (subset_univ _) (convex_Icc _ _),smooth,?_,fun x _ => bottom.2 x,
      by norm_num [eps],?_,by rw [atZero];norm_num,fun x _ => localBound x,
      by norm_num [coeff,eps],by norm_num [coeff,eps],fun x => ?_⟩
  · norm_num [domain,interior_Icc]
  · intro x hx
    unfold eps at hx
    constructor <;> linarith [hx.1,hx.2]
  · rw [bottom.1,atZero];ring
theorem denominator : 1 ≤ denom := by
  have h : 2 ≤ √(2 * π * |second 0|) := by
    apply Real.le_sqrt_of_sq_le
    rw [atZero,abs_one]
    linarith [Real.two_le_pi]
  unfold denom coeff eps scale
  linarith
theorem factor (j : ℕ) (hj : j = 2 ∨ j = 3) : sOne j + sTwo ≤ 4 := by
  have u : sOne j ≤ 2 := by
    apply smallExp
    rcases hj with rfl|rfl <;> norm_num [atZero,coeff,eps,scale]
  have v : sTwo ≤ 2 := (div_le_iff₀ (show 0 < denom by linarith [denominator])).mpr
    (by linarith [denominator])
  linarith
theorem claim (j : ℕ) (hj : j = 2 ∨ j = 3) :
    rhs j ≤ 2/125 ∧ 1/20 ≤ ∫ x in domain, actual x := by
  have e : 0 ≤ ∫ x, bell x := integral_nonneg fun _ => (exp_pos _).le
  refine ⟨?_,lower⟩
  unfold rhs
  linarith [mul_le_mul_of_nonneg_left (factor j hj) e,gaussian.2]
theorem both :
    rhs 2 < (∫ x in domain, actual x) ∧ rhs 3 < (∫ x in domain, actual x) := by
  have a := claim 2 (Or.inl rfl)
  have b := claim 3 (Or.inr rfl)
  constructor <;> linarith [a.1,a.2,b.1]
theorem rescale (n a : ℝ) (hn : 0 < n) :
    √(n*a) / n = √a / √n := by
  rw [Real.sqrt_mul hn.le]
  have p := Real.sqrt_pos.mpr hn
  field_simp
  nlinarith [congrArg (fun u : ℝ => u * √a) (Real.sq_sqrt hn.le)]
end
end LaplaceGap
