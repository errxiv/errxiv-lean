import LaplaceShape
open Set Real
namespace LaplaceLine
noncomputable section
variable (f g h : ℝ → ℝ) (a c e : ℝ)
def quad (x : ℝ) := a*x^2/2 - a*c*x^3/6
def linear (x : ℝ) := a*x - a*c*x^2/2
def speed := a*e/2 - a*c*e^2/6
def shape := ∀ x ∈ Icc 0 e, HasDerivAt f (g x) x ∧ HasDerivAt g (h x) x ∧ a-a*c*x ≤ h x
theorem derivative (x : ℝ) :
    HasDerivAt (quad a c) (linear a c x) x ∧ HasDerivAt (linear a c) (a-a*c*x) x := by
  have d := hasDerivAt_id' x
  constructor
  · convert (((d.pow 2).const_mul a).div_const 2).sub (((d.pow 3).const_mul (a*c)).div_const 6) using 1
    unfold linear
    ring
  · convert (d.const_mul a).sub (((d.pow 2).const_mul (a*c)).div_const 2) using 1
    ring
theorem lower (u : shape f g h a c e) (f0 : f 0 = 0) (g0 : g 0 = 0) :
    ∀ x ∈ Icc 0 e, quad a c x ≤ f x := by
  have t : ∀ x ∈ Icc 0 e, linear a c x ≤ g x := by
    apply image_le_of_deriv_right_le_deriv_boundary
      (show ContinuousOn (linear a c) (Icc 0 e) from
       fun x _ => (derivative a c x).2.continuousAt.continuousWithinAt)
      (fun x _ => (derivative a c x).2.hasDerivWithinAt) (show linear a c 0 ≤ g 0 by simp [linear,g0])
      (fun x hx => (u x hx).2.1.continuousAt.continuousWithinAt)
      (fun x hx => (u x (Ico_subset_Icc_self hx)).2.1.hasDerivWithinAt)
      (fun x hx => (u x (Ico_subset_Icc_self hx)).2.2)
  apply image_le_of_deriv_right_le_deriv_boundary
    (show ContinuousOn (quad a c) (Icc 0 e) from
     fun x _ => (derivative a c x).1.continuousAt.continuousWithinAt)
    (fun x _ => (derivative a c x).1.hasDerivWithinAt) (show quad a c 0 ≤ f 0 by simp [quad,f0])
    (fun x hx => (u x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (u x (Ico_subset_Icc_self hx)).1.hasDerivWithinAt)
    (fun x hx => t x (Ico_subset_Icc_self hx))
theorem along (a0 : 0 < a) (e0 : 0 < e) (small : c*e < 3) :
    0 < speed a c e := by
  unfold speed
  nlinarith [mul_pos (mul_pos a0 e0) (sub_pos.mpr small)]
theorem beyond (R : ℝ) (f0 : f 0 = 0) (cv : ConvexOn ℝ (Icc 0 R) f)
    (e0 : 0 < e) (q : quad a c e ≤ f e) :
    ∀ x ∈ Icc e R, speed a c e * x ≤ f x := by
  intro x hx
  have u := cv.secant_mono (left_mem_Icc.mpr (e0.le.trans (hx.1.trans hx.2)))
      (show e ∈ Icc 0 R from ⟨e0.le,hx.1.trans hx.2⟩)
      (show x ∈ Icc 0 R from ⟨e0.le.trans hx.1,hx.2⟩)
      e0.ne' (e0.trans_le hx.1).ne' hx.1
  simp only [f0,sub_zero] at u
  apply (le_div_iff₀ (e0.trans_le hx.1)).mp
  exact le_trans ((le_div_iff₀ e0).mpr (by unfold quad at q;unfold speed;linarith)) u
end
end LaplaceLine
