import Links
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Convex.Slope
open scoped RealInnerProductSpace Topology
open Set Filter
namespace SlopeBound
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (f : E → ℝ) (g : E → E) (L : ℝ)
def hasG := ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x
def bounded := ∀ x y, ‖g x - g y‖ ≤ L * ‖x-y‖
def upper := ∀ x y, f y ≤ f x + ⟪g x,y-x⟫ + L/2 * ‖y-x‖^2
def along := ∀ x y, ⟪g y-g x,y-x⟫ ≤ L * ‖y-x‖^2

theorem restrict (d : hasG f g) (x v : E) (t : ℝ) :
    HasDerivAt (fun r : ℝ => f (x + r • v)) ⟪g (x+t • v),v⟫ t := by
  have a : HasDerivAt (fun r : ℝ => x + r • v) v t := by
    simpa using (((hasDerivAt_id' t).smul_const v).const_add x)
  exact (d _).comp_hasDerivAt t a

theorem weak : bounded g L → along g L := by
  intro a x y
  refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (a _ _) (norm_nonneg _)

theorem descent (d : hasG f g) (a : along g L) : upper f g L := by
  intro x y
  let v := y-x
  let z := fun t : ℝ => x + t • v
  let F := fun t => f (z t)
  let B := fun t : ℝ => f x + t * ⟪g x,v⟫ + t^2*(L/2*‖v‖^2)
  have fa (t : ℝ) : HasDerivAt F ⟪g (z t),v⟫ t := restrict _ _ d x v t
  have ba (t : ℝ) : HasDerivAt B (⟪g x,v⟫ + L*t*‖v‖^2) t := by
    have b := hasDerivAt_id' t
    convert ((b.mul_const ⟪g x,v⟫).const_add (f x)).add
      ((b.pow 2).mul_const (L/2*‖v‖^2)) using 1
    norm_num
    ring
  have bound (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
      ⟪g (z t),v⟫ ≤ ⟪g x,v⟫ + L*t*‖v‖^2 := by
    rcases ht.1.eq_or_lt with e|p
    · simp [← e,z]
    have q := a x (z t)
    have sub : z t - x = t • v := add_sub_cancel_left _ _
    rw [sub,real_inner_smul_right,inner_sub_left,norm_smul,
      Real.norm_of_nonneg p.le,mul_pow] at q
    apply le_of_mul_le_mul_left _ p
    linarith
  have start : F 0 ≤ B 0 := by simp [F,z,B]
  have fin := image_le_of_deriv_right_le_deriv_boundary
    (show ContinuousOn F (Icc 0 1) from fun t _ => (fa t).continuousAt.continuousWithinAt)
    (fun t _ => (fa t).hasDerivWithinAt) start
    (fun t _ => (ba t).continuousAt.continuousWithinAt)
    (fun t _ => (ba t).hasDerivWithinAt) bound (right_mem_Icc.mpr zero_le_one)
  simpa [F,z,B,v] using fin

theorem supports (d : hasG f g) (c : ConvexOn ℝ univ f) :
    ∀ x, Bridge.Supports f x (g x) := by
  intro x y
  have der := (restrict _ _ d x (y-x) 0).tendsto_slope_zero_right
  have a : ⟪g x,y-x⟫ ≤ f y - f x := by
    simp only [zero_smul,add_zero,zero_add,smul_eq_mul] at der
    apply le_of_tendsto der
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
      with t p u
    change (0:ℝ) < t at p
    change t < 1 at u
    rw [inv_mul_le_iff₀ p]
    have w := c.2 (mem_univ x) (mem_univ y) (sub_nonneg.mpr u.le) p.le (sub_add_cancel 1 t)
    rw [show (1-t) • x + t • y = x + t • (y-x) by
      rw [sub_smul,one_smul,smul_sub];abel,smul_eq_mul,smul_eq_mul] at w
    linarith
  linarith
end
end SlopeBound
