import LaplaceLine
open Real Set MeasureTheory
namespace LaplaceLine
noncomputable section
def mass (n : ℝ) (f : ℝ → ℝ) (x : ℝ) := exp (-n*f x)
def bell (a n : ℝ) (x : ℝ) := exp (-n*(a*x^2/2))
def factor (a c e n : ℝ) := exp (n*a*c*e^3/6)
variable (f g h : ℝ → ℝ) (a c e n R : ℝ)
theorem tail (b : ℝ) (hb : 0 < b) (he : 0 < e) :
    (∫ x in e..R, exp (-b*x)) ≤ 1/b := by
  have t : IntervalIntegrable (fun x => exp (-b*x)) volume e R :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => -(1/b) * exp (-b*x)) _ t]
  · have a := Real.exp_le_one_iff.mpr (show -b*e ≤ 0 by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_left a (show (0:ℝ) ≤ 1/b by positivity),
        mul_nonneg (show (0:ℝ) ≤ 1/b by positivity) (exp_pos (-b*R)).le]
  · intro x _
    have d := ((hasDerivAt_id' x).const_mul (-b)).exp.const_mul (-(1/b))
    convert d using 1
    field_simp
theorem inside (ha : 0 < a) (hc : 0 ≤ c) (hn : 0 < n) (he : 0 < e)
    (cf : ContinuousOn f (Icc 0 e)) (q : ∀ x ∈ Icc 0 e, quad a c x ≤ f x) :
    (∫ x in (0:ℝ)..e,mass n f x) ≤ factor a c e n * ∫ x in (0:ℝ)..e,bell a n x := by
  rw [← intervalIntegral.integral_const_mul]
  have m : IntervalIntegrable (mass n f) volume 0 e := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le he.le]
    exact (continuousOn_const.mul cf).rexp
  apply intervalIntegral.integral_mono_on he.le m
    (Continuous.intervalIntegrable (by unfold bell;fun_prop) _ _)
  intro x hx
  unfold mass factor bell
  rw [← exp_add]
  apply exp_le_exp.mpr
  have d := mul_le_mul_of_nonneg_left (q x hx) hn.le
  unfold quad at d
  linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 3)
    (show 0 ≤ n*a*c by positivity)]
theorem side (ha : 0 < a) (hc : 0 ≤ c) (hn : 0 < n) (he : 0 < e) (hr : e ≤ R) (small : c*e < 3)
    (f0 : f 0 = 0) (g0 : g 0 = 0) (cv : ConvexOn ℝ (Icc 0 R) f)
    (cf : ContinuousOn f (Icc 0 R)) (u : shape f g h a c e) :
    (∫ x in (0:ℝ)..R,mass n f x) ≤ factor a c e n * (∫ x in (0:ℝ)..e,bell a n x) + 1/(n*speed a c e) := by
  have v := lower f g h a c e u f0 g0
  have p := along a c e ha he small
  have z : ContinuousOn (mass n f) (Icc 0 R) := (continuousOn_const.mul cf).rexp
  have l : IntervalIntegrable (mass n f) volume 0 e :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le he.le];exact z.mono (Icc_subset_Icc_right hr))
  have r : IntervalIntegrable (mass n f) volume e R :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hr];exact z.mono (Icc_subset_Icc_left he.le))
  rw [← intervalIntegral.integral_add_adjacent_intervals l r]
  refine add_le_add (inside f a c e n ha hc hn he (cf.mono (Icc_subset_Icc_right hr)) v) ?_
  refine le_trans ?_ (tail e R _ (mul_pos hn p) he)
  apply intervalIntegral.integral_mono_on hr r (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro x hx
  apply Real.exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left (beyond f a c e R f0 cv he (v e (right_mem_Icc.mpr he.le)) x hx) hn.le]
theorem twoSides (L : ℝ) (ha : 0 < a) (hc : 0 ≤ c) (hn : 0 < n) (he : 0 < e)
    (hl : e ≤ L) (hr : e ≤ R) (small : c*e < 3)
    (f0 : f 0 = 0) (g0 : g 0 = 0) (cv : ConvexOn ℝ (Icc (-L) R) f)
    (cf : ContinuousOn f (Icc (-L) R)) (u : shape f g h a c e)
    (v : shape (fun x => f (-x)) (fun x => -g (-x)) (fun x => h (-x)) a c e) :
    (∫ x in (-L)..R,mass n f x) ≤ factor a c e n * (∫ x in (-e)..e,bell a n x) + 2/(n*speed a c e) := by
  have l0 := he.trans_le hl
  have r0 := he.trans_le hr
  have r : Icc 0 R ⊆ Icc (-L) R := Icc_subset_Icc_left (by linarith)
  have l : MapsTo (fun t : ℝ => -t) (Icc 0 L) (Icc (-L) R) :=
    fun _ hx => ⟨neg_le_neg hx.2,le_trans (neg_nonpos.mpr hx.1) r0.le⟩
  have lc : ConvexOn ℝ (Icc 0 L) (fun x => f (-x)) := by
    refine ⟨convex_Icc _ _,?_⟩
    intro x hx y hy b d hb hd s
    simpa only [smul_neg,← neg_add] using cv.2 (l hx) (l hy) hb hd s
  have t := side f g h a c e n R ha hc hn he hr small f0 g0 (cv.subset r (convex_Icc _ _)) (cf.mono r) u
  have w := side (fun x => f (-x)) (fun x => -g (-x)) (fun x => h (-x)) a c e n L ha hc hn he hl small
    (by simpa using f0) (by simp [g0]) lc (cf.comp (by fun_prop) l) v
  have cm : ContinuousOn (mass n f) (Icc (-L) R) := (continuousOn_const.mul cf).rexp
  have p : IntervalIntegrable (mass n f) volume (-L) 0 :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le (by linarith : -L ≤ 0)];exact cm.mono (Icc_subset_Icc_right r0.le))
  have q : IntervalIntegrable (mass n f) volume 0 R :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le r0.le];exact cm.mono r)
  have bc : Continuous (bell a n) := by unfold bell;fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals p q,
    ← intervalIntegral.integral_add_adjacent_intervals (bc.intervalIntegrable (-e) 0) (bc.intervalIntegrable 0 e)]
  have flip := intervalIntegral.integral_comp_neg (a := 0) (b := L) (mass n f)
  have z := intervalIntegral.integral_comp_neg (a := 0) (b := e) (bell a n)
  simp only [neg_zero] at flip
  simp only [neg_zero,bell,neg_sq] at z
  unfold mass at w flip t ⊢
  unfold bell at w t ⊢
  rw [← flip,← z]
  exact le_trans (add_le_add w t) (le_of_eq (by ring))
end
end LaplaceLine
