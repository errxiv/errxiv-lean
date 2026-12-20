import CircleSharp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
open Complex Set
namespace CircleGrid
noncomputable section
def wave (t : ℝ) := Complex.exp (((2*Real.pi*t:ℝ):ℂ)*I)
theorem circle (t : ℝ) : ‖wave t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem opposite : ‖wave (1/2) - wave 0‖ = 2 ∧
    2*|Real.sin (2*Real.pi*((1:ℝ)/2-0))| = 0 := by
  have w : wave (1/2) = -1 := by
    rw [wave,show 2*Real.pi*(1/2) = Real.pi by ring,Complex.exp_pi_mul_I]
  constructor
  · rw [w,show wave 0 = 1 by simp [wave],show (-1:ℂ)-1 = -2 by ring,norm_neg]
    norm_num
  · rw [show 2*Real.pi*((1:ℝ)/2-0) = Real.pi by ring,Real.sin_pi]
    simp

theorem arc (x y : ℝ) : ‖wave x - wave y‖ ≤ 2*Real.pi*|x-y| := by
  have d (t : ℝ) : HasDerivAt wave (wave t * (((2*Real.pi:ℝ):ℂ)*I)) t := by
    have g : HasDerivAt (fun u : ℝ => 2*Real.pi*u) (2*Real.pi) t := by
      simpa using (hasDerivAt_id' t).const_mul (2*Real.pi)
    exact (g.ofReal_comp.mul_const I).cexp
  rw [← Real.norm_eq_abs]
  apply (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => (d t).differentiableAt) _ (mem_univ y) (mem_univ x)
  intro t _
  rw [(d t).deriv,norm_mul,circle,one_mul,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]

theorem periodic (x : ℝ) (m : ℤ) : wave (x+m) = wave x := by
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨m,?_⟩
  push_cast
  ring

theorem nearby (x : ℝ) (N : ℕ) (p : 0 < N) :
    ∃ j : ℕ, j < N ∧ ‖wave x - wave (j/N)‖ ≤ Real.pi/N := by
  let m : ℤ := ⌊x*N+1/2⌋
  let j : ℕ := (m%N).toNat
  have pos : (0:ℝ) < N := by exact_mod_cast p
  have t : (0:ℤ) < N := by exact_mod_cast p
  have q : (j:ℤ) = m%N := Int.toNat_of_nonneg (Int.emod_nonneg _ t.ne')
  have e : (j:ℝ) + (N:ℝ)*((m/N:ℤ):ℝ) = m := by
    exact_mod_cast (show (j:ℤ) + (N:ℤ)*(m/N) = m by rw [q,Int.emod_add_ediv])
  have w : (m:ℝ)/N = (j:ℝ)/N + ((m/N:ℤ):ℝ) := by
    field_simp
    linarith
  refine ⟨j,by exact_mod_cast (show (j:ℤ) < N by rw [q]; exact Int.emod_lt_of_pos m t),?_⟩
  rw [← periodic ((j:ℝ)/N) (m/N),← w]
  apply (arc _ _).trans
  have h : |x-(m:ℝ)/N| ≤ (1/2)/N := by
    rw [show x-(m:ℝ)/N = (x*N-m)/N by field_simp,abs_div,abs_of_pos pos,div_le_div_iff_of_pos_right pos,abs_le]
    have a : (m:ℝ) ≤ x*N+1/2 := Int.floor_le _
    have b : x*N+1/2 < (m:ℝ)+1 := Int.lt_floor_add_one _
    constructor <;> linarith
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*Real.pi)).trans_eq (by ring)

theorem parameter (w : ℂ) (u : ‖w‖ = 1) : ∃ t, wave t = w := by
  have nz : 2*Real.pi ≠ 0 := by positivity
  refine ⟨w.arg/(2*Real.pi),?_⟩
  rw [wave,mul_div_cancel₀ _ nz]
  simpa [u] using Complex.norm_mul_exp_arg_mul_I w

theorem grid (n N : ℕ) (c : ℕ → ℂ) (p : 0 < N) (r B : ℝ)
    (low : Real.pi*n/N ≤ r) (hi : r < 1)
    (b : ∀ j : ℕ, j < N → ‖poly n c (wave (j/N))‖ ≤ B) :
    cap n c (B/(1-r)) := by
  have cont : Continuous (poly n c) :=
    (show Differentiable ℂ (poly n c) from fun z => (derivative n c z).differentiableAt).continuous
  obtain ⟨w,hw,top⟩ := (isCompact_sphere (0:ℂ) 1).exists_isMaxOn
    ⟨1,mem_sphere_zero_iff_norm.mpr norm_one⟩ cont.norm.continuousOn
  have unit' := mem_sphere_zero_iff_norm.mp hw
  have bound : cap n c ‖poly n c w‖ :=
    fun u hu => top (mem_sphere_zero_iff_norm.mpr hu)
  obtain ⟨t,rfl⟩ := parameter w unit'
  obtain ⟨j,hj,near⟩ := nearby t N p
  let z := wave (j/N)
  have step := along n n (enough n n le_rfl) c _ bound (wave t) z unit'.le (circle _).le
  have diff : ‖poly n c (wave t)‖ - ‖poly n c z‖ ≤ r * ‖poly n c (wave t)‖ := by
    refine (le_abs_self _).trans ((abs_norm_sub_norm_le _ _).trans (step.trans ?_))
    calc
      _ ≤ n * ‖poly n c (wave t)‖ * (Real.pi/N) :=
        mul_le_mul_of_nonneg_left near (by positivity)
      _ = Real.pi*n/N * ‖poly n c (wave t)‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right low (norm_nonneg _)
  have bj : ‖poly n c z‖ ≤ B := b j hj
  intro x hx
  apply (bound x hx).trans
  rw [le_div_iff₀ (by linarith : 0 < 1-r)]
  linarith

end
end CircleGrid
