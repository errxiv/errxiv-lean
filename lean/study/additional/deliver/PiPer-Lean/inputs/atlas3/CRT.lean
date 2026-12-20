import Shell
import Compression
open Uniform Orders
namespace Noisy
noncomputable section
variable {I H : Type} [DecidableEq I] [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
def bound (A B ε η : ℝ) :=
  (√13*((2*√3*ε + 2*B*η)/(√3*A-B)) + 2*η)/(2*√3)

theorem algebra {u v w A B ε η : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hy : 0 ≤ η)
    (_hb : 0 ≤ B) (gap : B < √3*A) (parts : w^2 = u^2 + v^2)
    (tail : v ≤ (u + 2*η)/(2*√3)) (head : A*u ≤ 2*ε+B*((u+2*η)/√3)) :
    w ≤ bound A B ε η := by
  have r := Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<3)
  have g := sub_pos.mpr gap
  have t : u ≤ (2*√3*ε + 2*B*η)/(√3*A-B) := by
    rw [le_div_iff₀ g]
    rw [← mul_div_assoc,← sub_le_iff_le_add',le_div_iff₀ r] at head
    linarith
  have b : w ≤ (√13*u+2*η)/(2*√3) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [parts,div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    have j := pow_le_pow_left₀ hv tail 2
    rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at j
    have z : 1 ≤ √13 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13),Real.sqrt_nonneg 13]
    have lin := mul_le_mul_of_nonneg_right z (mul_nonneg hu hy)
    rw [add_sq,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)]
    linarith
  exact b.trans (div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left t (Real.sqrt_nonneg _)) le_rfl) (by positivity))

theorem stability (a : I → H) (x y : I → ℝ) (s : Finset I) (k : ℕ) (hk : 0 < k)
    (kn : 3*k ≤ Fintype.card I) (hs : s.card ≤ k)
    (A B ε : ℝ) (hb : 0 ≤ B) (gap : B < √3*A)
    (up : globalUpper a (3*k) (B^2)) (lo : restrictedLower a (4*k) (A^2))
    (cost : M Finset.univ y ≤ M Finset.univ x)
    (data : ‖W a (y-x) Finset.univ‖ ≤ 2*ε) :
    norm2 Finset.univ (y-x) ≤ bound A B ε (M sᶜ x/√(k:ℝ)) := by
  let h := y-x
  let K := √(k:ℝ)
  have kp : 0 < K := by unfold K;positivity
  have root : 0 < √3 := by positivity
  have eq : K^2 = k := Real.sq_sqrt (Nat.cast_nonneg k)
  obtain ⟨u,su,cu,te,tb⟩ := residual a h s (by omega) kn (√3*K) B
    (mul_pos root kp) hb (by rw [mul_pow,eq,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)];push_cast;rfl) up
  have scale : M sᶜ h / (√3*K) ≤ (norm2 u h + 2*(M sᶜ x/K))/√3 := by
    have z := inside h s u su K kp.le (by rw [eq];exact_mod_cast hs)
    have l : M sᶜ h ≤ M s h + 2*M sᶜ x := cone s x y cost
    rw [mul_comm,← div_div,div_le_div_iff_of_pos_right root,div_le_iff₀ kp]
    rw [add_mul,mul_assoc,div_mul_cancel₀ _ kp.ne']
    linarith
  have whole : W a h u + W a h uᶜ = W a h Finset.univ :=
    Finset.sum_add_sum_compl u _
  have t : ‖W a h u‖ ≤ 2*ε + ‖W a h uᶜ‖ := by
    have v := norm_sub_le (W a h Finset.univ) (W a h uᶜ)
    rw [← whole,add_sub_cancel_right] at v
    rw [← whole] at data
    exact v.trans (add_le_add data le_rfl)
  have low : A * norm2 u h ≤ ‖W a h u‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow,square]
    exact lo _ (by omega) _
  have c := low.trans (t.trans (add_le_add le_rfl
    (tb.trans (mul_le_mul_of_nonneg_left scale hb))))
  have half : norm2 uᶜ h ≤ (norm2 u h + 2*(M sᶜ x/K))/(2*√3) := by
    apply te.trans
    rw [mul_comm (2:ℝ) (√3*K),←div_div,mul_comm (2:ℝ) (√3),←div_div _ (√3) 2]
    exact div_le_div_of_nonneg_right scale (by norm_num : (0:ℝ) ≤ 2)
  apply algebra (nonneg _ _) (nonneg _ _) (div_nonneg (Uniform.nonneg _ _) kp.le)
    hb gap _ half c
  rw [square,square,square,E,E,E,Finset.sum_add_sum_compl]

theorem threshold {d e : ℝ} (hd : 0 ≤ d) (t : d+3*e < 2) :
    √(1+d) < √3 * √(1-e) := by
  have z : 0 < 1-e := by linarith
  rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
  exact Real.sqrt_lt_sqrt (by positivity) (by linarith)

theorem theorem12 (a : I → H) (x y : I → ℝ) (s : Finset I) (k : ℕ)
    (hk : 0 < k) (kn : 3*k ≤ Fintype.card I) (hs : s.card ≤ k)
    (d e ε : ℝ) (hd : 0 ≤ d) (t : d+3*e < 2)
    (r : RIP a (3*k) d) (l : RIP a (4*k) e)
    (b : H) (noise : ‖b-W a x Finset.univ‖ ≤ ε) (fits : ‖b-W a y Finset.univ‖ ≤ ε)
    (cost : M Finset.univ y ≤ M Finset.univ x) :
    norm2 Finset.univ (y-x) ≤ bound (√(1-e)) (√(1+d)) ε (M sᶜ x/√(k:ℝ)) := by
  apply stability a x y s k hk kn hs _ _ ε (Real.sqrt_nonneg _) (threshold hd t) _ _ cost
  · have eq : W a (y-x) Finset.univ = b-W a x Finset.univ - (b-W a y Finset.univ) := by
      simp only [W,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]
      abel
    rw [eq]
    exact (norm_sub_le _ _).trans (by linarith)
  · rw [Real.sq_sqrt (by linarith : 0 ≤ 1+d)]
    exact ((Orders.windowsRule _ _ _).mp r).1
  · rw [Real.sq_sqrt (by linarith : 0 ≤ 1-e)]
    exact ((Orders.windowsRule _ _ _).mp l).2
end
end Noisy
