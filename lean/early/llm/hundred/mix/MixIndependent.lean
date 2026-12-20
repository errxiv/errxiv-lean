import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace P004.Mixtral

/-- p.2 (1)(2), p.3 (3): ideal reals, fixed routing, fixed output coordinate. -/
theorem top2_shift_invariant (a b u v m : ℝ) :
    (Real.exp a * u + Real.exp b * v) / (Real.exp a + Real.exp b) =
    (Real.exp (a - m) * u + Real.exp (b - m) * v) /
      (Real.exp (a - m) + Real.exp (b - m)) := by
  have hden : Real.exp a + Real.exp b ≠ 0 := by positivity
  have hm : Real.exp (-m) ≠ 0 := by positivity
  have ha : Real.exp (a - m) = Real.exp a * Real.exp (-m) := by
    rw [sub_eq_add_neg, Real.exp_add]
  have hb : Real.exp (b - m) = Real.exp b * Real.exp (-m) := by
    rw [sub_eq_add_neg, Real.exp_add]
  have hd : Real.exp a * Real.exp (-m) + Real.exp b * Real.exp (-m) =
      (Real.exp a + Real.exp b) * Real.exp (-m) := by ring
  rw [ha, hb, hd]
  field_simp
  ring

end P004.Mixtral
