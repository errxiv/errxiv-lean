import GaussianTest
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
open Set Real Filter Topology
namespace LaplaceGap
noncomputable section
def radius (x : ℝ) := √(1+10000000000*x^2)
def psi (x : ℝ) := (radius x-1)/10000000000
def slope (x : ℝ) := x/radius x
def second (x : ℝ) := 1/(radius x)^3
theorem sq (x : ℝ) : (radius x)^2 = 1+10000000000*x^2 := Real.sq_sqrt (by positivity)
theorem pos (x : ℝ) : 0 < radius x := by unfold radius;positivity
theorem one (x : ℝ) : 1 ≤ radius x := by nlinarith [sq x,pos x,sq_nonneg x]
theorem ceiling (x : ℝ) : radius x ≤ 1+100000*|x| := by
  nlinarith [sq x,pos x,abs_nonneg x,sq_abs x]
theorem bottom : psi 0 = 0 ∧ ∀ x, psi 0 ≤ psi x := by
  have e : psi 0 = 0 := by norm_num [psi,radius]
  refine ⟨e,fun x => ?_⟩
  rw [e,psi]
  linarith [one x]
theorem upper (x : ℝ) : psi x ≤ |x|/100000 := by unfold psi;linarith [ceiling x]
theorem continuousRadius : Continuous radius := by unfold radius;fun_prop
theorem rootDeriv (u : ℝ) (h : 0 < u) : HasDerivAt Real.sqrt (2*√u)⁻¹ u := by
  refine HasDerivAt.of_local_left_inverse Real.continuous_sqrt.continuousAt
    (f := fun v => v^2) ?_ (by positivity) ?_
  · simpa using (hasDerivAt_id' (√u)).pow 2
  · filter_upwards [lt_mem_nhds h] with y hy using Real.sq_sqrt (le_of_lt hy)
theorem radiusDeriv (x : ℝ) : HasDerivAt radius (10000000000*x/radius x) x := by
  let f (t : ℝ) := 1+10000000000*t^2
  have d := (((hasDerivAt_id' x).pow 2).const_mul 10000000000).const_add 1
  have b := (rootDeriv (f x) (by unfold f;positivity)).comp x d
  convert b using 1
  change 10000000000*x/radius x = (2*radius x)⁻¹ * _
  ring
theorem first (x : ℝ) : HasDerivAt psi (slope x) x := by
  convert ((radiusDeriv x).sub_const 1).div_const 10000000000 using 1
  unfold slope
  ring
theorem next (x : ℝ) : HasDerivAt slope (second x) x := by
  have q := (pos x).ne'
  convert (hasDerivAt_id' x).div (radiusDeriv x) q using 1
  unfold second
  field_simp
  linear_combination -(radius x)^3 * (sq x)
theorem smooth : ContDiff ℝ 2 psi := by
  rw [show (2 : WithTop ℕ∞) = 1+1 by rfl,contDiff_succ_iff_deriv]
  refine ⟨fun x => (first x).differentiableAt,by simp,?_⟩
  rw [show deriv psi = slope from funext fun x => (first x).deriv,
    show (1 : WithTop ℕ∞) = 0+1 by rfl,contDiff_succ_iff_deriv]
  refine ⟨fun x => (next x).differentiableAt,by simp,?_⟩
  rw [show deriv slope = second from funext fun x => (next x).deriv,contDiff_zero]
  exact continuous_const.div (continuousRadius.pow 3) fun x => pow_ne_zero _ (pos x).ne'
theorem tangent (x y : ℝ) : psi x + slope x*(y-x) ≤ psi y := by
  have key : 1+10000000000*x*y ≤ radius x * radius y := by
    have q : (1+10000000000*x*y)^2 ≤ (radius x * radius y)^2 := by
      rw [mul_pow,sq,sq]
      nlinarith [sq_nonneg (x-y)]
    nlinarith [mul_pos (pos x) (pos y)]
  unfold psi slope
  apply le_of_mul_le_mul_left _ (pos x)
  have c : radius x*(x/radius x) = x := mul_div_cancel₀ _ (pos x).ne'
  nlinarith [sq x,congrArg (fun r : ℝ => r*(y-x)) c]
theorem convex : ConvexOn ℝ univ psi := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  let z := a*x+b*y
  have l := mul_le_mul_of_nonneg_left (tangent z x) ha
  have r := mul_le_mul_of_nonneg_left (tangent z y) hb
  change psi z ≤ _
  have hz : z = a*x+b*y := rfl
  calc psi z = a*(psi z+slope z*(x-z))+b*(psi z+slope z*(y-z)) := by
          linear_combination -(psi z - slope z*z)*hab + (slope z)*hz
       _ ≤ _ := add_le_add l r
theorem localBound (x : ℝ) :
    |second x-second 0| ≤ 300000*|second 0| * |x| := by
  have h : second 0 = 1 := by norm_num [second,radius]
  rw [h,abs_one,second]
  have r := one x
  have p := pos x
  have z := one_le_pow₀ r (n:=3)
  rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ (pow_pos p 3)).mpr (by linarith)))]
  calc
    _ ≤ 3*(radius x-1) := by
      field_simp
      rw [div_le_iff₀ (pow_pos p 3)]
      nlinarith [mul_nonneg (sq_nonneg (radius x-1))
          (show 0 ≤ 3*radius x^2+2*radius x+1 by positivity)]
    _ ≤ _ := by linarith [ceiling x]
end
end LaplaceGap
