import WidthEvent
open Module Real MeasureTheory
namespace WidthCap
noncomputable section
def limit (m n : ℕ) (a : ℝ) := a*√(m:ℝ)/√(1+log ((n:ℝ)/m))
theorem threshold (t a : ℝ) (ht : 2 ≤ t) (ha : 0 < a) (big : 16 < a^2*t) :
    2 ≤ a*√(t^2)/√(1+log (t^6/t^2)) := by
  have p : 0 < t := by linarith
  rw [Real.sqrt_sq p.le,show t^6/t^2=t^4 by field_simp;ring,Real.log_pow]
  have l := Real.log_nonneg (show 1 ≤ t by linarith)
  push_cast
  have g : 0 < 1+4*log t := by linarith
  apply (le_div_iff₀ (Real.sqrt_pos.mpr g)).mpr
  have k : (2*√(1+4*log t))^2 ≤ (a*t)^2 := by
    rw [mul_pow,Real.sq_sqrt g.le,mul_pow]
    nlinarith [mul_lt_mul_of_pos_right big p,Real.log_le_sub_one_of_pos p]
  exact le_of_sq_le_sq k (by positivity)
theorem exponent (t b : ℝ) (ht : 2 ≤ t) (hb : 0 < b) (big : 18 < b*t) :
    (t^2+1)*log (1+2*t^6) < b*(t^6-t^2) := by
  have p : 0 < t := by linarith
  have p2 : 1 ≤ t^2 := by nlinarith
  have u : log (1+2*t^6) ≤ 9*t := by
    have le : 1+2*t^6 ≤ 3*t^6 := by linarith [one_le_pow₀ (show 1 ≤ t by linarith) (n:=6)]
    apply le_trans (Real.log_le_log (by positivity) le)
    rw [log_mul (by norm_num) (by positivity),log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos p,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  have l : t^4 ≤ t^6-t^2 := by
    have g : 2 ≤ t^2 := by nlinarith
    have v : t^2 ≤ t^4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right g (show 0 ≤ t^4 by positivity)]
  calc
    _ ≤ (t^2+1)*(9*t) := mul_le_mul_of_nonneg_left u (by positivity)
    _ ≤ 18*t^3 := by nlinarith [mul_le_mul_of_nonneg_right p2 p.le]
    _ < b*t^4 := by nlinarith [mul_lt_mul_of_pos_right big (show 0 < t^3 by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_left l hb.le
theorem choose (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (N : ℕ) :
    ∃ m n : ℕ, N < m ∧ m < n ∧ 2 ≤ limit m n a ∧
      (1+2*(n:ℝ))^(m+1)*exp (-b*((n:ℝ)-m)) < 1 := by
  obtain ⟨t,h⟩ := exists_nat_gt (2+16/a^2+18/b+N)
  have p : (0:ℝ) < 16/a^2 := by positivity
  have q : (0:ℝ) < 18/b := by positivity
  have ht : (2:ℝ) ≤ t := by linarith [(Nat.cast_nonneg (α:=ℝ) N)]
  have ht' : 2 ≤ t := by exact_mod_cast ht
  have lg : (N:ℝ) < t := by linarith
  have first : 16 < a^2*t := (div_lt_iff₀' (by positivity : 0 < a^2)).mp (by linarith [(Nat.cast_nonneg (α:=ℝ) N)])
  have last : 18 < b*t := (div_lt_iff₀' hb).mp (by linarith [(Nat.cast_nonneg (α:=ℝ) N)])
  refine ⟨t^2,t^6,?_,?_,?_,?_⟩
  · have a' : N < t := by exact_mod_cast lg
    nlinarith
  · exact pow_lt_pow_right₀ (by omega) (by decide)
  · unfold limit
    push_cast
    exact threshold t a ht ha first
  · apply (Real.log_neg_iff (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_pow,log_exp]
    push_cast
    linarith [exponent t b ht hb last]
def invariant {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (Y : Ω → Submodule ℝ (V n)) :=
  ∀ (Q : V n ≃ₗᵢ[ℝ] V n) (e : V n), μ.real (close Y e) =
    μ.real {w | ∃ x ∈ Y w, ‖Q x‖ = 1 ∧ dist (Q x) e < 1/(n:ℝ)}
theorem same {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (Y : Ω → Submodule ℝ (V n)) (h : invariant μ Y) : uniform μ Y := by
  intro v e hv he
  let Q := (Submodule.span ℝ ({v-e} : Set (V n)))ᗮ.reflection
  have q : Q v = e := Submodule.reflection_sub (hv.trans he.symm)
  rw [h Q e]
  simp only [← q,Q.norm_map,Q.isometry.dist_eq]
  rfl
theorem incompatible (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (N : ℕ) :
    ∃ m n : ℕ, N < m ∧ m < n ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (Y : Ω → Submodule ℝ (V n)), (∀ w, finrank ℝ (Y w) = n-m) → invariant μ Y →
        ∀ S : Set Ω, MeasurableSet S → S ⊆ good Y (limit m n a) →
          μ.real S < 1 - exp (-b*((n:ℝ)-m)) := by
  obtain ⟨m,n,lt,d,p,h⟩ := choose a b ha hb N
  refine ⟨m,n,lt,d,?_⟩
  intro Ω inst μ prob Y rank inv S ms sub
  let k : Fin n := ⟨m,d⟩
  have i : close Y (EuclideanSpace.single k 1) ⊆ Sᶜ := by
    rintro w ⟨x,hx,q,j⟩ hw
    exact not_le.mpr (near k x j) (p.trans (sub hw x hx q))
  have u := measureReal_mono (μ := μ) i
  rw [measureReal_compl ms,measureReal_univ_eq_one] at u
  have z := cap μ Y m d (fun w => (rank w).ge) (same μ Y inv) _ (by simp : ‖EuclideanSpace.single k (1:ℝ)‖ = 1)
  by_contra! c
  have r : μ.real (close Y (EuclideanSpace.single k 1)) ≤ exp (-b*((n:ℝ)-m)) := by linarith
  exact (not_le.mpr h) (z.trans (mul_le_mul_of_nonneg_left r (by positivity)))
end
end WidthCap
