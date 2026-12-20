import Margin
open Sparse Topology
namespace SmallP
noncomputable section
variable {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (A : (I → ℝ) →L[ℝ] F) (k : ℕ)
def mass (p : ℝ) (x : I → ℝ) (s : Finset I) := ∑ i ∈ s, |x i|^p
def null (p : ℝ) := ∀ x, A x = 0 → x ≠ 0 → ∀ s : Finset I, s.card ≤ k →
  mass p x s < mass p x sᶜ
def exactP (p : ℝ) := ∀ x, (supp x).card ≤ k → ∀ y, A y = A x → y ≠ x →
  mass p x Finset.univ < mass p y Finset.univ
def early (P : ℝ → Prop) := ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ p : ℝ, 0 < p → p ≤ b → P p
def eventualNull := early (null A k)
def eventualExact := early (exactP A k)
def oneNull := ∃ p : ℝ, 0 < p ∧ p < 1 ∧ null A k p
def oneExact := ∃ p : ℝ, 0 < p ∧ p < 1 ∧ exactP A k p

theorem rangeP {c : ℝ} (hc : 0 < c) :
    early (fun p => (k:ℝ) < ((k:ℝ)+1)*c^p) := by
  have e : Continuous (fun p : ℝ => ((k:ℝ)+1)*c^p) :=
    continuous_const.mul (Real.continuous_const_rpow hc.ne')
  have t := e.continuousAt (x:=0)
  obtain ⟨d,hd,q⟩ := Metric.continuousAt_iff.mp t 1 zero_lt_one
  refine ⟨min d 1/2,by positivity,by linarith [min_le_right d (1:ℝ)],?_⟩
  intro p hp ps
  have a := q (x:=p) (by rw [dist_zero_right,Real.norm_eq_abs,abs_of_pos hp];linarith [min_le_left d (1:ℝ)])
  rw [Real.dist_eq,Real.rpow_zero,mul_one,abs_lt] at a
  linarith [a.1]

theorem normalNull {c : ℝ} (hc : 0 < c) (x : I → ℝ) (hx : ‖x‖ = 1)
    (t : Finset I) (ht : 2*k < t.card) (large : ∀ i ∈ t, c ≤ |x i|)
    {p : ℝ} (hp : 0 < p) (e : (k:ℝ) < ((k:ℝ)+1)*c^p)
    (s : Finset I) (hs : s.card ≤ k) : mass p x s < mass p x sᶜ := by
  have ub : mass p x s ≤ ∑ _i ∈ s, (1:ℝ) := by
    apply Finset.sum_le_sum
    intro i _
    have a := norm_le_pi_norm x i
    rw [hx,Real.norm_eq_abs] at a
    exact Real.rpow_le_one (abs_nonneg _) a hp.le
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at ub
  have h : k+1 ≤ (t \ s).card := by have := Finset.le_card_sdiff s t;omega
  have hh : (k:ℝ)+1 ≤ (t \ s).card := by exact_mod_cast h
  have lb : ((k:ℝ)+1)*c^p ≤ mass p x sᶜ := by
    calc
      _ ≤ ((t \ s).card:ℝ)*c^p := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hc.le _)
      _ = ∑ _i ∈ t \ s, c^p := by simp [nsmul_eq_mul]
      _ ≤ mass p x (t \ s) := Finset.sum_le_sum fun i hi =>
        Real.rpow_le_rpow hc.le (large i (Finset.mem_sdiff.mp hi).1) hp.le
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2)
        (fun i _ _ => Real.rpow_nonneg (abs_nonneg _) _)
  exact (ub.trans (by exact_mod_cast hs : (s.card:ℝ) ≤ k)).trans_lt (e.trans_le lb)

omit [DecidableEq I] [Fintype I] in
theorem homogeneous (c p : ℝ) (x : I → ℝ) (s : Finset I) :
    mass p (c • x) s = |c|^p * mass p x s := by
  simp only [mass,Pi.smul_apply,smul_eq_mul,abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _),Finset.mul_sum]

theorem powers : margin A k → eventualNull A k := by
  rintro ⟨c,hc,h⟩
  obtain ⟨b,bp,b1,good⟩ := rangeP k hc
  refine ⟨b,bp,b1,?_⟩
  intro p hp ps x hx ne s hs
  have pos := norm_pos_iff.mpr ne
  have dir : ‖x‖⁻¹ • x ∈ directions A := by
    change ‖‖x‖⁻¹ • x‖ = 1 ∧ A _ = 0
    simp [norm_smul,abs_of_pos pos,inv_mul_cancel₀ pos.ne',hx]
  obtain ⟨t,ht,u⟩ := h _ dir
  have m := normalNull k hc _ dir.1 t ht u hp (good p hp ps) s hs
  rw [homogeneous,homogeneous] at m
  exact (mul_lt_mul_iff_of_pos_left (Real.rpow_pos_of_pos
    (abs_pos.mpr (inv_pos.mpr pos).ne') p)).mp m
end
end SmallP
