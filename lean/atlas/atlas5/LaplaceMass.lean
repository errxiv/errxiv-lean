import LaplaceShape
open Set Real Filter Topology MeasureTheory
namespace LaplaceGap
noncomputable section
theorem smallExp {t : ℝ} (ht : t ≤ 1/2) : exp t ≤ 2 := by
  rw [← neg_neg t,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith [add_one_le_exp (-t)]
def bell (x : ℝ) := exp (-1000000 * (x^2/2))
def cap (x : ℝ) := exp (1/2-1000*x)
theorem half (R : ℝ) (hr : 0 ≤ R) :
    (∫ x in (0:ℝ)..R, bell x) ≤ 1/500 := by
  have t : IntervalIntegrable cap volume 0 R :=
    Continuous.intervalIntegrable (by unfold cap;fun_prop) _ _
  have k : (∫ x in (0:ℝ)..R,bell x) ≤ ∫ x in (0:ℝ)..R,cap x := by
    apply intervalIntegral.integral_mono_on hr
      (Continuous.intervalIntegrable (by unfold bell;fun_prop) _ _) t
    intro x _
    apply exp_le_exp.mpr
    nlinarith [sq_nonneg (1000*x-1)]
  refine k.trans ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => -(1/1000) * cap x) _ t]
  · have a : cap 0 ≤ 2 := smallExp (by norm_num)
    have b : 0 < cap R := exp_pos _
    linarith
  · intro x _
    have d := (((hasDerivAt_id' x).const_mul 1000).const_sub (1/2)).exp.const_mul (-(1/1000))
    unfold cap
    convert d using 1
    ring
theorem segment (R : ℝ) (hr : 0 ≤ R) :
    (∫ x in Icc (-R) R, bell x) ≤ 1/250 := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  have c : Continuous bell := by unfold bell;fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable (-R) 0) (c.intervalIntegrable 0 R)]
  have h := intervalIntegral.integral_comp_neg (a:=0) (b:=R) bell
  simp only [bell,neg_sq,neg_zero] at h
  have p := half R hr
  unfold bell at p ⊢
  linarith
theorem gaussian : Integrable bell volume ∧ (∫ x, bell x) ≤ (1:ℝ)/250 := by
  let S (n : ℕ) := Icc (-(n:ℝ)) (n:ℝ)
  have m : Monotone S := by
    intro i j le
    have p : (i:ℝ) ≤ (j:ℝ) := by exact_mod_cast le
    exact Icc_subset_Icc (neg_le_neg p) p
  have u : (⋃ n,S n) = univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨n,hn⟩ := exists_nat_gt |x|
    exact mem_iUnion.mpr ⟨n,abs_le.mp hn.le⟩
  have c : Continuous bell := by unfold bell;fun_prop
  have p (x : ℝ) : 0 ≤ bell x := (exp_pos _).le
  have a : (∫⁻ x, ENNReal.ofReal (bell x)) ≤ ENNReal.ofReal (1/250) := by
    let w := fun x => ENNReal.ofReal (bell x)
    have z := m.measure_iUnion (μ := volume.withDensity w)
    rw [u,withDensity_apply w MeasurableSet.univ,Measure.restrict_univ] at z
    refine z.le.trans (iSup_le fun n => ?_)
    rw [withDensity_apply w measurableSet_Icc]
    have v : IntegrableOn bell (S n) volume := c.integrableOn_Icc
    exact (ofReal_integral_eq_lintegral_ofReal v (Eventually.of_forall p)).symm.le.trans
      (ENNReal.ofReal_le_ofReal (segment n (Nat.cast_nonneg n)))
  have i : Integrable bell volume := ⟨c.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall p)).mpr (a.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal i (Eventually.of_forall p)] at a
  exact ⟨i,(ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp a⟩
def actual (x : ℝ) := exp (-1000000 * psi x)
def domain := Icc (-(1:ℝ)/20) (1/20)
theorem lower : (1:ℝ)/20 ≤ ∫ x in domain, actual x := by
  have c : Continuous actual := by
    exact (continuous_const.mul smooth.continuous).rexp
  have m : (∫ _x in domain, (1:ℝ)/2) ≤ ∫ x in domain, actual x := by
    apply setIntegral_mono_on (continuous_const.integrableOn_Icc) (c.integrableOn_Icc) measurableSet_Icc
    intro x hx
    have h : |x| ≤ 1/20 := abs_le.mpr ⟨by linarith [hx.1],hx.2⟩
    unfold actual
    linarith [add_one_le_exp (-1000000*psi x),upper x]
  rw [setIntegral_const,domain,Real.volume_real_Icc,smul_eq_mul] at m
  unfold domain
  norm_num at m ⊢
  exact m
end
end LaplaceGap
