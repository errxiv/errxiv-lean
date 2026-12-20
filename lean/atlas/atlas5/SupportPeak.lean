import Scaling
open Sparse Scaling Noisy Orders Finset
namespace SupportPeak
noncomputable section
variable {I : Type} [Fintype I] (x : I → ℝ)

theorem denominator : Real.sqrt (supp x).card = 0 ↔ x = 0 := by
  rw [Real.sqrt_eq_zero (by positivity),Nat.cast_eq_zero,Finset.card_eq_zero]
  constructor
  · intro e
    ext i
    by_contra ne
    have := (Sparse.mem x i).mpr ne
    simp [e] at this
  · rintro rfl
    ext i
    simp [Sparse.mem]

theorem product : size x ≤ ‖x‖ * Real.sqrt (supp x).card := by
  have a : E x univ = E x (supp x) := by
    symm
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
      have t : x i = 0 := not_not.mp fun ne => hi ((Sparse.mem x i).mpr ne)
      simp [t]
  apply le_of_sq_le_sq _ (by positivity)
  rw [Noisy.square,a,mul_pow,Real.sq_sqrt (by positivity),mul_comm]
  refine (Finset.sum_le_sum (fun i (_ : i ∈ supp x) => show (x i)^2 ≤ ‖x‖^2 from ?_)).trans_eq ?_
  · have le := norm_le_pi_norm x i
    simpa [sq_abs] using pow_le_pow_left₀ (norm_nonneg _) le 2
  · simp

theorem quotient (ne : x ≠ 0) : size x / Real.sqrt (supp x).card ≤ ‖x‖ := by
  exact (div_le_iff₀ (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm (mt (denominator x).mp ne)))).mpr (product x)

theorem margin (k : ℕ) (ne : x ≠ 0) (hx : (supp x).card ≤ k)
    (ε : ℝ) (p : ε * 2 * Real.sqrt k < 1) : 2 * ε * size x < ‖x‖ := by
  have t : size x ≤ ‖x‖ * Real.sqrt k := (product x).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hx)) (norm_nonneg _))
  have v := mul_lt_mul_of_pos_right p (norm_pos_iff.mpr ne)
  have st : 0 < Real.sqrt k := lt_of_le_of_ne (Real.sqrt_nonneg _) (by
    intro eq
    rw [← eq] at t
    linarith [Scaling.positive x ne])
  apply lt_of_mul_lt_mul_right _ st.le
  nlinarith [mul_lt_mul_of_pos_right p (Scaling.positive x ne)]

theorem separation (k : ℕ) (ne : x ≠ 0) (hx : (supp x).card ≤ k)
    (ε : ℝ) (p : ε * 2 * Real.sqrt k < 1) (v : I → ℝ) (i : I)
    (approximation : ∀ j, |v j - x j| ≤ ε * size x)
    (best : ∀ j, |v j| ≤ |v i|) : i ∈ supp x := by
  by_contra outside
  have e : x i = 0 := not_not.mp fun w => outside ((Sparse.mem x i).mpr w)
  have h := approximation i
  rw [e,sub_zero] at h
  refine (not_le.mpr (margin x k ne hx ε p)) ((pi_norm_le_iff_of_nonneg (by linarith [abs_nonneg (v i)] )).mpr ?_)
  intro j
  rw [Real.norm_eq_abs]
  have ts := abs_add_le (v j) (-(v j - x j))
  rw [abs_neg,show v j + -(v j - x j) = x j by ring] at ts
  linarith [best j,approximation j]

theorem atZero (i : I) : (∀ j, |(0 : I → ℝ) j| ≤ |(0 : I → ℝ) i|) ∧
    i ∉ supp (0 : I → ℝ) := by simp [Sparse.mem]

theorem sharpen (k : ℕ) (hk : 1 ≤ k) (δ : ℝ) (lo : 0 ≤ δ) (u : δ < 1/(3 * Real.sqrt k)) :
    δ < 1 ∧ δ/(1-δ)*2*Real.sqrt k < 1 := by
  have sk : (1:ℝ) ≤ Real.sqrt k := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ k by exact_mod_cast hk)
  have h := (lt_div_iff₀ (by linarith : (0:ℝ) < 3 * Real.sqrt k)).mp u
  have d : δ < 1 := by nlinarith
  refine ⟨d,?_⟩
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_lt_iff₀ (by linarith)]
  nlinarith

theorem first (k : ℕ) (hk : 1 ≤ k) (ne : x ≠ 0) (hx : (supp x).card ≤ k)
    (δ : ℝ) (lo : 0 ≤ δ) (u : δ < 1/(3 * Real.sqrt k))
    (v : I → ℝ) (i : I)
    (q : ∀ j, |v j - x j| ≤ δ/(1-δ) * size x)
    (best : ∀ j, |v j| ≤ |v i|) : i ∈ supp x :=
  separation x k ne hx _ (sharpen k hk δ lo u).2 v i q best

theorem thresholds (k : ℕ) (hk : 1 ≤ k) :
    1/(3*Real.sqrt k) < 1/Real.sqrt (2*k) ∧
    1/Real.sqrt (2*k) ≤ 1/Real.sqrt ((k:ℝ)+1) ∧
    (1/Real.sqrt (2*k) = 1/Real.sqrt ((k:ℝ)+1) ↔ k = 1) := by
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h0 : (0:ℝ) < k := by linarith
  have lt : Real.sqrt (2*k) < 3*Real.sqrt k := by
    nlinarith [Real.sq_sqrt h0.le,Real.sq_sqrt (show (0:ℝ) ≤ 2*k by positivity),
      Real.sqrt_nonneg (k:ℝ),Real.sqrt_nonneg (2*(k:ℝ))]
  refine ⟨one_div_lt_one_div_of_lt (by positivity) lt,
    one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_sqrt (by linarith)),?_⟩
  constructor
  · intro e
    rw [one_div,one_div,inv_inj] at e
    have a := Real.sq_sqrt (show (0:ℝ) ≤ 2*k by positivity)
    rw [e,Real.sq_sqrt (by positivity)] at a
    exact_mod_cast (show (k:ℝ) = 1 by linarith)
  · rintro rfl
    norm_num

end
end SupportPeak
