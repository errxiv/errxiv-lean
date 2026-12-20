import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Set Real
namespace GaussianTest
noncomputable section

def weight (x : ℝ) := exp (-(x^2)/2)
def major (x : ℝ) := exp (9/8 - 3/2*x)
theorem center : (5:ℝ)/3 ≤ ∫ x in (-1:ℝ)..1, weight x := by
  let f := fun x : ℝ => 1-x^2/2
  have hf : IntervalIntegrable f volume (-1) 1 :=
    Continuous.intervalIntegrable (by unfold f;fun_prop) _ _
  have e : (∫ x in (-1:ℝ)..1, f x) = (5:ℝ)/3 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => x-x^3/6) _ hf]
    · norm_num
    · intro x _
      have d := (hasDerivAt_id' x).sub (((hasDerivAt_id' x).pow 3).div_const 6)
      convert d using 1
      unfold f
      ring
  rw [← e]
  apply intervalIntegral.integral_mono_on (by norm_num) hf
    (Continuous.intervalIntegrable (by unfold weight;fun_prop) _ _)
  intro x _
  unfold weight f
  linarith [Real.add_one_le_exp (-(x^2)/2)]

theorem oneSide : (∫ x in (1:ℝ)..3, weight x) ≤ 16/33 := by
  have hg : IntervalIntegrable major volume 1 3 :=
    Continuous.intervalIntegrable (by unfold major;fun_prop) _ _
  have a : (∫ x in (1:ℝ)..3, weight x) ≤ ∫ x in (1:ℝ)..3, major x := by
    apply intervalIntegral.integral_mono_on (by norm_num)
      (Continuous.intervalIntegrable (by unfold weight;fun_prop) _ _) hg
    intro x _
    apply exp_le_exp.mpr
    nlinarith [sq_nonneg (x-3/2)]
  refine a.trans ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => -(2/3) * major x) _ hg]
  · have t : major 1 ≤ 8/11 := by
      rw [major,show (9:ℝ)/8-3/2*1 = -(3/8) by norm_num, Real.exp_neg]
      apply (inv_le_iff_one_le_mul₀ (exp_pos _)).mpr
      linarith [add_one_le_exp (3/8)]
    have p : 0 < major 3 := Real.exp_pos _
    linarith
  · intro x _
    have d := (((hasDerivAt_id' x).const_mul (3/2)).const_sub (9/8)).exp.const_mul (-(2/3))
    unfold major
    convert d using 1
    ring

theorem otherSide : (∫ x in (-3:ℝ)..(-1),weight x) ≤ 16/33 := by
  have h := intervalIntegral.integral_comp_neg (a:=1) (b:=3) weight
  simp only [weight,neg_sq] at h
  unfold weight at *
  rw [← h]
  exact oneSide

theorem demand : (32:ℝ)/87 < 1-exp (-(1/2)) := by
  rw [Real.exp_neg]
  have a : (8:ℝ)/5 ≤ exp (1/2) := by
    have u := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/8+1) (add_one_le_exp (1/8)) 4
    rw [← exp_nat_mul,show (↑(4:ℕ):ℝ)*(1/8) = 1/2 by norm_num] at u
    linarith
  have t := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<8/5) a
  rw [one_div] at t
  linarith

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]
def normalLaw (m : Measure ℝ) :=
  ∃ c : ℝ, 0 < c ∧ ∀ s : Set ℝ, MeasurableSet s → m.real s = c * ∫ x in s, weight x

def good : Set ℝ := {x | 1 ≤ x^2 ∧ x^2 ≤ 9}
def invGood : Set ℝ := {x | 1/9 ≤ (x^2)⁻¹ ∧ (x^2)⁻¹ ≤ 1}

theorem cap (h : normalLaw μ) : μ.real good ≤ 32/87 := by
  obtain ⟨c,p,d⟩ := h
  have a : c * (5/3) ≤ μ.real (Ioo (-1) 1) := by
    rw [d _ measurableSet_Ioo,← integral_Icc_eq_integral_Ioo,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact mul_le_mul_of_nonneg_left center p.le
  have b : μ.real (Icc 1 3) ≤ c * (16/33) := by
    rw [d _ measurableSet_Icc,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 3)]
    exact mul_le_mul_of_nonneg_left oneSide p.le
  have f : μ.real (Icc (-3) (-1)) ≤ c * (16/33) := by
    rw [d _ measurableSet_Icc,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-3:ℝ) ≤ -1)]
    exact mul_le_mul_of_nonneg_left otherSide p.le
  have z : good ⊆ Icc 1 3 ∪ Icc (-3) (-1) := by
    rintro x ⟨l,u⟩
    rcases le_total 0 x with g | g
    · exact Or.inl ⟨by nlinarith,by nlinarith⟩
    · exact Or.inr ⟨by nlinarith,by nlinarith⟩
  have u := measureReal_mono (μ:=μ) z
  rw [measureReal_union _ measurableSet_Icc] at u
  · have dis : Disjoint good (Ioo (-1) 1) := by
      rw [Set.disjoint_left]
      rintro x ⟨l,_⟩ ⟨le,ri⟩
      nlinarith
    have t := measureReal_mono (μ:=μ) (subset_univ (good ∪ Ioo (-1) 1))
    rw [measureReal_union dis measurableSet_Ioo,measureReal_univ_eq_one] at t
    linarith
  · rw [Set.disjoint_left]
    rintro x ⟨l,_⟩ ⟨_,r⟩
    linarith

theorem inverse : invGood ⊆ good := by
  rintro x ⟨a,b⟩
  have z : 0 < x^2 := by
    apply lt_of_le_of_ne (sq_nonneg _)
    intro e
    rw [← e] at a
    norm_num at a
  constructor
  · simpa using (inv_le_iff_one_le_mul₀ z).mp b
  · have t := mul_le_mul_of_nonneg_right a z.le
    rw [inv_mul_cancel₀ z.ne'] at t
    linarith

theorem fails (h : normalLaw μ) : μ.real good < 1-exp (-(1/2)) ∧
    μ.real invGood < 1-exp (-(1/2)) :=
  ⟨(cap μ h).trans_lt demand,((measureReal_mono inverse).trans (cap μ h)).trans_lt demand⟩

theorem reduceScalar : {x : ℝ | (1-2*√(1/1))^2 ≤ x^2/1 ∧ x^2/1 ≤ (2*√(1/1)+1)^2} = good ∧
    {x : ℝ | 1/(2*√(1/1)+1)^2 ≤ (x^2/1)⁻¹ ∧ (x^2/1)⁻¹ ≤ 1/(1-2*√(1/1))^2} = invGood := by
  norm_num [good,invGood]

end
end GaussianTest
