import CRT
open Uniform Orders
namespace Noisy
noncomputable section
theorem estimate {ε η : ℝ} (ep : 0 ≤ ε) (et : 0 ≤ η) :
    bound (√(1-1/5)) (√(1+1/5)) ε η ≤ 7.95*ε + 5.61*η := by
  have root : 1.732 ≤ √3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]
  have a : 1.5491 ≤ √3 * √(1-1/5) := by
    rw [←Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3*(1-1/5)),Real.sqrt_nonneg (3*(1-1/5))]
  have b : √(1+1/5) ≤ 1.0955 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1+1/5)]
  have f : √13 ≤ 3.606 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)]
  let R := √3*√(1-1/5)-√(1+1/5)
  have r : 0.4536 ≤ R := by unfold R;linarith
  have rp : 0 < R := lt_of_lt_of_le (by norm_num) r
  have e : √13/R ≤ 7.95 := by rw [div_le_iff₀ rp];linarith
  have m : (√13/R*√(1+1/5)+1)/√3 ≤ 5.61 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ)<√3)]
    linarith [mul_le_mul e b (Real.sqrt_nonneg _) (by norm_num)]
  calc
    _ = √13/R*ε + ((√13/R*√(1+1/5)+1)/√3)*η := by
      unfold bound
      change (√13*((2*√3*ε + 2*√(1+1/5)*η)/R) + 2*η)/(2*√3) = _
      field_simp
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right e ep) (mul_le_mul_of_nonneg_right m et)

variable {I H : Type} [DecidableEq I] [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
theorem numeric (a : I → H) (x y : I → ℝ) (s : Finset I) (k : ℕ)
    (hk : 0 < k) (kn : 3*k ≤ Fintype.card I) (hs : s.card ≤ k)
    (r : RIP a (4*k) (1/5))
    (ε : ℝ) (b : H) (noise : ‖b-W a x Finset.univ‖ ≤ ε) (fits : ‖b-W a y Finset.univ‖ ≤ ε)
    (cost : M Finset.univ y ≤ M Finset.univ x) :
    norm2 Finset.univ (y-x) ≤ 7.95*ε + 5.61*(M sᶜ x/√(k:ℝ)) :=
  (theorem12 a x y s k hk kn hs (1/5) (1/5) ε (by norm_num) (by norm_num)
    (Orders.restrict _ r (by omega)) r b noise fits cost).trans
      (estimate ((norm_nonneg _).trans noise)
        (div_nonneg (Uniform.nonneg _ _) (Real.sqrt_nonneg _)))

theorem theorem11 (a : I → H) (x y : I → ℝ) (s : Finset I) (k : ℕ)
    (hk : 0 < k) (kn : 3*k ≤ Fintype.card I) (hs : s.card ≤ k) (hx : Hard.fits s x)
    (d e ε : ℝ) (hd : 0 ≤ d) (t : d+3*e < 2)
    (r : RIP a (3*k) d) (l : RIP a (4*k) e)
    (b : H) (noise : ‖b-W a x Finset.univ‖ ≤ ε) (fits : ‖b-W a y Finset.univ‖ ≤ ε)
    (cost : M Finset.univ y ≤ M Finset.univ x) :
    norm2 Finset.univ (y-x) ≤ (√13/(√3*√(1-e)-√(1+d)))*ε := by
  have h := theorem12 a x y s k hk kn hs d e ε hd t r l b noise fits cost
  have z : M sᶜ x = 0 := Finset.sum_eq_zero (fun i hi => by
    rw [hx i (Finset.mem_compl.mp hi),abs_zero])
  rw [z,zero_div] at h
  have pos := sub_pos.mpr (threshold hd t)
  refine h.trans_eq ?_
  unfold bound
  rw [mul_zero,add_zero,mul_zero,add_zero]
  field_simp
  ring
end
end Noisy
