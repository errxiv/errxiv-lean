import Mathlib.Analysis.SpecialFunctions.Exp

namespace P004.Mixtral

theorem top2_shift_invariant (a b u v m : ℝ) :
    (Real.exp a * u + Real.exp b * v) / (Real.exp a + Real.exp b) =
    (Real.exp (a - m) * u + Real.exp (b - m) * v) /
      (Real.exp (a - m) + Real.exp (b - m)) := by
  have hm : Real.exp m ≠ 0 := Real.exp_ne_zero m
  rw [Real.exp_sub, Real.exp_sub]
  have hnum : Real.exp a / Real.exp m * u + Real.exp b / Real.exp m * v
      = (Real.exp a * u + Real.exp b * v) / Real.exp m := by
    field_simp
  have hden : Real.exp a / Real.exp m + Real.exp b / Real.exp m
      = (Real.exp a + Real.exp b) / Real.exp m := by
    field_simp
  rw [hnum, hden, div_div_div_cancel_right₀ hm]
