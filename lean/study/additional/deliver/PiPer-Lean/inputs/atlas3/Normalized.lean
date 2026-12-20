import Extremal
namespace Orders
noncomputable section
variable {I H : Type} [DecidableEq I] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
def unitColumns (a : I → H) := ∀ i, ‖a i‖^2 = 1
theorem unitGain {a : I → H} {m n : ℕ} {δ : ℝ}
    (h : unitColumns a) (hm : 2 ≤ m) (mn : m ≤ n) (hd : 0 ≤ δ)
    (r : RIP a m δ) : RIP a n (((n:ℝ)-1)/(m-1)*δ) := by
  intro s hs x
  have e : 0 ≤ E x s := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hp : (0:ℝ) < m-1 := sub_pos.mpr (by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) hm)
  by_cases c : m ≤ s.card
  · have z : diag a x s = 0 := by
      unfold unitColumns at h
      unfold diag
      simp [norm_smul,mul_pow,h,Real.norm_eq_abs]
    have v := inductionBound hm r x s c
    rw [z,mul_zero,add_zero,abs_mul,abs_of_pos hp] at v
    apply (mul_le_mul_iff_of_pos_left hp).mp
    refine v.trans ?_
    have u : (s.card:ℝ) ≤ n := by exact_mod_cast hs
    calc
      _ ≤ ((n:ℝ)-1)*δ*E x s :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hd) e
      _ = _ := by field_simp
  · have u : (m:ℝ) ≤ n := by exact_mod_cast mn
    have b : 1 ≤ ((n:ℝ)-1)/(m-1) := (le_div_iff₀ hp).mpr (by linarith)
    exact (r s (le_of_not_ge c) x).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hd b) e)

theorem sharpUnit {n m : ℕ} {δ u : ℝ} (hm : 2 ≤ m) (mn : m ≤ n) (hd : 0 ≤ δ) (h1 : δ ≤ 1) :
    (∀ a : Fin n → Space (Fin n), unitColumns a → RIP a m δ → RIP a n u) ↔
      ((n:ℝ)-1)/(m-1)*δ ≤ u := by
  constructor
  · intro h
    have m2 : (2:ℝ) ≤ m := by exact_mod_cast hm
    have mp : (0:ℝ) < m-1 := by linarith
    let b := δ/((m:ℝ)-1)
    have hb : 0 ≤ b := by unfold b;positivity
    have bd : b ≤ δ := (div_le_iff₀ mp).mpr (le_mul_of_one_le_right hd (by linarith))
    have ha : 0 ≤ 1-b := by linarith
    let a : Fin n → Space (Fin n) := columns (1-b) b
    have norm : unitColumns a := by
      intro i
      rw [← real_inner_self_eq_norm_sq,gram ha hb,if_pos rfl]
      ring
    have r : RIP a m δ := by
      apply template ha hb (by linarith)
      have em : b*((m:ℝ)-1) = δ := div_mul_cancel₀ _ mp.ne'
      linarith
    have t : globalUpper a n (1+u) := by
      intro s hs x
      have top := (abs_le.mp (h a norm r s hs x)).2
      unfold gap at top
      linarith
    have v := necessaryUpper (by omega) ha hb t
    unfold b at v
    simp only [div_eq_mul_inv] at v ⊢
    linarith
  · intro h a ha r s hs x
    exact (unitGain ha hm mn hd r s hs x).trans (mul_le_mul_of_nonneg_right h
      (Finset.sum_nonneg fun i _ => sq_nonneg _))
end
end Orders
