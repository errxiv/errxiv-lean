import NoiseGrowth
open Finset Sparse Noisy FibreTest Fused
open Orders
open scoped RealInnerProductSpace
namespace PaperLab
noncomputable section
open CompleteEight

open Noise OnePoint
namespace Pair
abbrev V := Fin 2 → ℝ
def signal : V := ![1,0]
def move (r : ℝ) : V := ![-r,r]
variable (c : ℝ)
def M : V →L[ℝ] ℝ := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 2 => ℝ) 0 +
    c • ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 2 => ℝ) 1

theorem reads (h : V) : M c h = h 0 + c*h 1 := rfl
theorem support : supp signal = {0} := by ext i;fin_cases i <;> simp [signal,supp]
theorem size (h : V) : norm2 (supp signal) h = |h 0| := by
  simp [support,norm2,E,Real.sqrt_sq_eq_abs]
theorem trash (h : V) : outside signal h = |h 1| := by
  simp [outside,signal,Fin.sum_univ_succ]
theorem act (h : V) : action signal (target signal) h = h 0 := by
  rw [action,support,sum_singleton]
  norm_num [target,sign,signal]

theorem constants (hc : 0 ≤ c) (C D : ℝ) :
    stable (M c) signal C D ↔ c ≤ C ∧ 1 ≤ D := by
  constructor
  · intro p
    have u := p ![-c,1]
    have v := p ![1,0]
    norm_num [reads,trash,size,Real.norm_eq_abs,abs_of_nonneg hc] at u v
    exact ⟨u,v⟩
  · rintro ⟨u,v⟩ h
    rw [reads,trash,size,Real.norm_eq_abs]
    have j := abs_sub (h 0+c*h 1) (c*h 1)
    rw [add_sub_cancel_right,abs_mul,abs_of_nonneg hc] at j
    linarith only [j,mul_le_mul_of_nonneg_right u (abs_nonneg (h 1)),
      mul_le_mul_of_nonneg_left v (abs_nonneg (h 0+c*h 1))]

theorem feasible (hc : 0 ≤ c) (e q B : ℝ) (he : 0 ≤ e) (hq : 0 ≤ q) (hb : 0 ≤ B) :
    row (M c) signal (target signal) e q B ↔ c*(1-e) ≤ q ∧ 1-e ≤ B := by
  rw [rowIff _ _ _ he hq hb]
  constructor
  · intro p
    have u := p ![-c,1]
    have v := p ![1,0]
    norm_num [act,envelope,reads,trash,size,Real.norm_eq_abs,abs_of_nonneg hc] at u v
    constructor <;> linarith
  · rintro ⟨u,v⟩ h
    have z := ((constants c hc c 1).mpr ⟨le_rfl,le_rfl⟩) h
    rw [size] at z
    rw [act,envelope,size]
    have p : 0 ≤ outside signal h := by rw [trash]; positivity
    rcases le_total e 1 with t|t
    · linarith only [mul_le_mul_of_nonneg_left z (sub_nonneg.mpr t),
        mul_le_mul_of_nonneg_left v (norm_nonneg (M c h)),mul_le_mul_of_nonneg_left u p]
    · linarith only [mul_le_mul_of_nonneg_left t (abs_nonneg (h 0)),mul_nonneg p hq,
        mul_nonneg (norm_nonneg (M c h)) hb]

theorem competitor (hc : c ≤ 1) (r : ℝ) (hr : 0 ≤ r) (lim : r ≤ 1) :
    mass (signal + move r) = mass signal ∧ outside signal (move r) = r ∧
    ‖M c (move r)‖ = (1-c)*r := by
  have z : 0 ≤ 1 + -r := by linarith
  have t : -r+c*r ≤ 0 := by nlinarith
  rw [trash,reads]
  norm_num [mass,move,signal,Fin.sum_univ_succ,Real.norm_eq_abs,abs_of_nonneg z,
    abs_of_nonneg hr,abs_of_nonpos t]
  ring

theorem attained (hc : 0 ≤ c) (lt : c < 1) (e r : ℝ) (he : 0 ≤ e) (le : e ≤ 1)
    (hr : 0 < r) (lim : r ≤ 1) :
    stable (M c) signal c 1 ∧ row (M c) signal (target signal) e (c*(1-e)) (1-e) ∧
    c*(1-e)+c*e < 1 ∧ mass (signal + move r) = mass signal ∧ 0 < ‖M c (move r)‖ ∧
    outside signal (move r) = (0+((1-e)+1*e)*‖M c (move r)‖)/(1-(c*(1-e)+c*e)) := by
  obtain ⟨a,t,u⟩ := competitor c lt.le r hr.le lim
  have v : c*(1-e)+c*e=c := by ring
  have n := sub_nonneg.mpr le
  refine ⟨(constants c hc _ _).mpr ⟨le_rfl,le_rfl⟩,
    (feasible c hc _ _ _ he (mul_nonneg hc n) n).mpr ⟨le_rfl,le_rfl⟩,by rwa [v],a,?_,?_⟩
  · rw [u]
    exact mul_pos (sub_pos.mpr lt) hr
  · rw [t,u,v,eq_div_iff (sub_pos.mpr lt).ne']
    ring

end Pair
end
end PaperLab
