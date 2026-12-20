import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
open MeasureTheory Set Real Filter
open scoped Topology
#check intervalIntegral.integral_hasDerivAt_right
#check intervalIntegral.integral_pos
#check intermediate_value_Icc'
#check HasDerivAt.congr_of_eventuallyEq
#check HasDerivAt.log
#check intervalIntegral.integral_const
#check intervalIntegral.integral_add_adjacent_intervals
#check HasDerivAt.div
#check ContinuousAt.eventually_ne
#check HasDerivAt.const_div
#check HasDerivAt.mul_const
