import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
open MeasureTheory Set Real Filter
open scoped Topology
namespace BellMass
noncomputable section
variable (c : ℝ)
def g (x : ℝ) := c * exp (-(x^2))
def G (x : ℝ) := ∫ t in (0:ℝ)..x, g c t
def z (x : ℝ) := g c x / G c x
def psi (v x : ℝ) := v*x^2 - (1-v)*log (G c x)

theorem continuous_g : Continuous (g c) := by unfold g;fun_prop
theorem integ (x y : ℝ) : IntervalIntegrable (g c) volume x y :=
  (continuous_g c).intervalIntegrable _ _
theorem dg (x : ℝ) : HasDerivAt (g c) (-2*x*g c x) x := by
  convert (((hasDerivAt_id' x).pow 2).neg.exp.const_mul c) using 1
  unfold g
  ring
theorem dG (x : ℝ) : HasDerivAt (G c) (g c x) x :=
  intervalIntegral.integral_hasDerivAt_right (integ c 0 x)
    (continuous_g c).stronglyMeasurable.stronglyMeasurableAtFilter (continuous_g c).continuousAt
theorem pos (hc : 0 < c) (x : ℝ) (hx : 0 < x) : 0 < G c x :=
  intervalIntegral.integral_pos hx (continuous_g c).continuousOn
   (fun _ _ => (mul_pos hc (exp_pos _)).le)
   ⟨x,⟨hx.le,le_rfl⟩,mul_pos hc (exp_pos _)⟩

theorem decreasing (hc : 0 < c) {x y : ℝ} (a : 0 ≤ x) (b : x ≤ y) : g c y ≤ g c x :=
  mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) hc.le

theorem tangent (hc : 0 < c) (x y : ℝ) (a : 0 ≤ x) (b : 0 ≤ y) :
    G c y - G c x ≤ (y-x)*g c x := by
  unfold G
  rcases le_total x y with h|h
  · have t := intervalIntegral.integral_mono_on h (integ c x y)
      (intervalIntegrable_const (c := g c x)) (fun t ht => decreasing c hc a ht.1)
    rw [intervalIntegral.integral_const,smul_eq_mul] at t
    linarith [intervalIntegral.integral_add_adjacent_intervals (integ c 0 x) (integ c x y)]
  · have t := intervalIntegral.integral_mono_on h (intervalIntegrable_const (c := g c x))
      (integ c y x) (fun t ht => decreasing c hc (b.trans ht.1) ht.2)
    rw [intervalIntegral.integral_const,smul_eq_mul] at t
    linarith [intervalIntegral.integral_add_adjacent_intervals (integ c 0 y) (integ c y x)]

theorem root (hc : 0 < c) : ∃ x, 0 < x ∧ z c x = x := by
  have f : Continuous (G c) := continuous_iff_continuousAt.mpr fun t => (dG c t).continuousAt
  have q := tangent c hc 1 0 zero_le_one le_rfl
  have u : G c 0 = 0 := by simp [G]
  have t : g c 0 = c := by simp [g]
  have e := intermediate_value_Icc' (zero_le_one : (0:ℝ) ≤ 1)
    ((continuous_g c).sub (continuous_id.mul f)).continuousOn
  obtain ⟨x,h,v⟩ := e (show (0:ℝ) ∈ _ from ⟨by simp only [Pi.sub_apply,Pi.mul_apply,id_eq];linarith,
    by simp only [Pi.sub_apply,Pi.mul_apply,id_eq];linarith⟩)
  change g c x - x*G c x = 0 at v
  have a : 0 < x := lt_of_le_of_ne h.1 (by intro o;subst x;linarith)
  exact ⟨x,a,(div_eq_iff (pos c hc x a).ne').mpr (by linarith)⟩

theorem minimum (hc : 0 < c) (x : ℝ) (a : 0 < x) (h : z c x = x)
    (y : ℝ) (b : 0 < y) (n : x ≠ y) : psi c (1/3) x < psi c (1/3) y := by
  have i := pos c hc x a
  have j := pos c hc y b
  have t := log_le_sub_one_of_pos (div_pos j i)
  rw [log_div j.ne' i.ne'] at t
  have v : G c y / G c x ≤ 1 + (y-x)*x := by
    apply (div_le_iff₀ i).mpr
    have r := tangent c hc x y a.le b.le
    rw [(div_eq_iff i.ne').mp h] at r
    linarith
  unfold psi
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr n)]
end
end BellMass
