import GradCases
open scoped RealInnerProductSpace Topology
open Set Filter
namespace LocalGap
noncomputable section

def quartic (x : ℝ) := x^2 - x^4
def slopeQ (x : ℝ) := 2*x - 4*x^3
def accelQ (x : ℝ) := 2 - 12*x^2

theorem derivatives (x : ℝ) :
    HasDerivAt quartic (slopeQ x) x ∧ HasDerivAt slopeQ (accelQ x) x := by
  have a := hasDerivAt_id' x
  constructor
  · convert (a.pow 2).sub (a.pow 4) using 1
    simp [slopeQ]
  · convert (a.const_mul 2).sub ((a.pow 3).const_mul 4) using 1
    simp [accelQ]
    ring

theorem counter :
    (∀ x, HasDerivAt quartic (slopeQ x) x ∧ HasDerivAt slopeQ (accelQ x) x ∧ accelQ x ≤ 2) ∧
    IsLocalMin quartic 0 ∧ quartic 1 - quartic 0 < (slopeQ 1)^2/(2*2) := by
  refine ⟨fun x => ⟨(derivatives x).1,(derivatives x).2,?_⟩,?_,?_⟩
  · unfold accelQ
    nlinarith [sq_nonneg x]
  · apply Filter.Eventually.mono (Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) zero_lt_one)
    rintro y ⟨a,b⟩
    unfold quartic
    nlinarith [mul_nonneg (sq_nonneg y) (mul_nonneg (sub_nonneg.mpr b.le) (sub_nonneg.mpr a.le))]
  · norm_num [quartic,slopeQ]

variable (f g h : ℝ → ℝ) (C : ℝ)
theorem right (dd : ∀ x, HasDerivAt g (h x) x) (b : ∀ x, h x ≤ C)
    {x y : ℝ} (p : x ≤ y) : g y - g x ≤ C * (y - x) := by
  let B := fun t => g x + C * (t - x)
  have e (t : ℝ) : HasDerivAt B C t := by
    simpa [B] using ((((hasDerivAt_id' t).sub_const x).const_mul C).const_add (g x))
  have a := image_le_of_deriv_right_le_deriv_boundary
    (show ContinuousOn g (Icc x y) from fun t _ => (dd t).continuousAt.continuousWithinAt)
    (fun t _ => (dd t).hasDerivWithinAt) (show g x ≤ B x by simp [B])
    (fun t _ => (e t).continuousAt.continuousWithinAt)
    (fun t _ => (e t).hasDerivWithinAt) (fun t _ => b t) (right_mem_Icc.mpr p)
  unfold B at a
  linarith

theorem equivalent (d : ∀ x, HasDerivAt f (g x) x) (dd : ∀ x, HasDerivAt g (h x) x) :
    (∀ x, h x ≤ C) ↔ SlopeBound.upper f g C := by
  have hg : SlopeBound.hasG f g := by
    intro x
    convert (d x).hasFDerivAt using 1
  rw [SlopeBound.upperAlong _ _ _ hg]
  constructor
  · intro b x y
    simp only [Real.norm_eq_abs,sq_abs,RCLike.inner_apply,conj_trivial]
    rcases le_total x y with p|p
    · nlinarith [mul_le_mul_of_nonneg_left (right g h C dd b p) (sub_nonneg.mpr p)]
    · nlinarith [mul_le_mul_of_nonneg_left (right g h C dd b p) (sub_nonneg.mpr p)]
  · intro a x
    apply le_of_tendsto (dd x).tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin] with t p
    change (0:ℝ) < t at p
    have q := a x (x+t)
    simp only [Real.norm_eq_abs,sq_abs,RCLike.inner_apply,conj_trivial,add_sub_cancel_left] at q
    rw [smul_eq_mul,inv_mul_le_iff₀ p]
    apply le_of_mul_le_mul_left _ p
    linarith

theorem repair (d : ∀ x, HasDerivAt f (g x) x) (dd : ∀ x, HasDerivAt g (h x) x)
    (p : 0 < C) (b : ∀ x, h x ≤ C) (m x : ℝ) (min : f m ≤ f (x - g x / C)) :
    (g x)^2 / (2*C) ≤ f x - f m := by
  have a := (equivalent f g h C d dd).mp b x (x - g x / C)
  simp only [Real.norm_eq_abs,sq_abs,RCLike.inner_apply,conj_trivial] at a
  have e : f x + (x - g x / C - x) * g x + C/2 * (x - g x / C - x)^2 =
      f x - (g x)^2 / (2*C) := by field_simp; ring
  linarith
end
end LocalGap
