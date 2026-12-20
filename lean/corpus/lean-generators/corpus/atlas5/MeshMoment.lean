import GaussianTest
import Mathlib.Analysis.InnerProductSpace.PiL2
open MeasureTheory Set Real GaussianTest
namespace Mesh
noncomputable section
theorem small (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : normalLaw μ) :
    μ.real (Icc (-1/2) (1/2)) ≤ 3/5 := by
  obtain ⟨c,p,d⟩ := h
  have a : c * (5/3) ≤ μ.real (Ioo (-1) 1) := by
    rw [d _ measurableSet_Ioo,← integral_Icc_eq_integral_Ioo,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact mul_le_mul_of_nonneg_left center p.le
  have b := measureReal_mono (μ:=μ) (subset_univ (Ioo (-1) 1))
  rw [measureReal_univ_eq_one] at b
  have g : (∫ x in (-1/2:ℝ)..(1/2),weight x) ≤ 1 := by
    have j : (∫ x in (-1/2:ℝ)..(1/2),weight x) ≤
        ∫ _ in (-1/2:ℝ)..(1/2),(1:ℝ) := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        (Continuous.intervalIntegrable (by unfold weight;fun_prop) _ _)
        (continuous_const.intervalIntegrable _ _)
      intro x _
      exact Real.exp_le_one_iff.mpr (by linarith [sq_nonneg x])
    norm_num at j
    linarith
  rw [d _ measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1/2:ℝ) ≤ 1/2)]
  linarith [mul_le_mul_of_nonneg_left g p.le]

variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
structure Standard (X : Ω → ℝ) : Prop where
  meas : Measurable X
  law : normalLaw (μ.map X)
  first : Integrable (fun a => |X a|) μ
  second : Integrable (fun a => X a ^ 2) μ
  unit : (∫ a, X a ^ 2 ∂μ) = 1

theorem moment {X : Ω → ℝ} (h : Standard μ X) :
    1/5 ≤ (∫ a, |X a| ∂μ) ∧ (∫ a, |X a| ∂μ) ≤ 1 := by
  let s := X ⁻¹' Icc (-1/2) (1/2)
  have ms : MeasurableSet s := h.meas measurableSet_Icc
  haveI : IsProbabilityMeasure (μ.map X) := ⟨by rw [Measure.map_apply h.meas MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have p := small _ h.law
  rw [measureReal_def, Measure.map_apply h.meas measurableSet_Icc] at p
  change μ.real s ≤ _ at p
  constructor
  · have q := integral_mono (μ:=μ) (integrable_const (1:ℝ))
      ((h.first.const_mul 2).add ((integrable_const (1:ℝ)).indicator ms)) (by
        intro a
        change 1 ≤ 2 * |X a| + s.indicator (fun _ => (1:ℝ)) a
        by_cases t : a ∈ s
        · rw [indicator_of_mem t]; linarith [abs_nonneg (X a)]
        · rw [indicator_of_not_mem t]
          have f : 1/2 < |X a| := by
            by_contra! f
            exact t ⟨by linarith [(abs_le.mp f).1],(abs_le.mp f).2⟩
          linarith)
    simp only [Pi.add_apply] at q
    rw [integral_add (h.first.const_mul 2) ((integrable_const (1:ℝ)).indicator ms),
      integral_const_mul,integral_indicator_const _ ms] at q
    simp at q
    linarith
  · have q := integral_mono (μ:=μ) (h.first.const_mul 2)
      (h.second.add (integrable_const (1:ℝ))) (by
        intro a
        change 2 * |X a| ≤ (X a)^2+1
        nlinarith [sq_abs (X a),sq_nonneg (|X a|-1)])
    simp only [Pi.add_apply] at q
    rw [integral_add h.second (integrable_const (1:ℝ)),integral_const_mul,h.unit] at q
    simp at q
    linarith
end
end Mesh
