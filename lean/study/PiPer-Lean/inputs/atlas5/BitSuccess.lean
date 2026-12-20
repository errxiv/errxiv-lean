import BitTail
open Real Finset Orders
namespace Sampling
noncomputable section
open Classical
variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]
  (w : X → ℝ) (f : I → X → ℝ) (K δ : ℝ) (m : ℕ)

def column (s : Fin m → X) (i : I) : EuclideanSpace ℝ (Fin m) :=
  (WithLp.equiv 2 (Fin m → ℝ)).symm fun j => f i (s j) / √m
def square (i : I) (x : X) := (f i x)^2
def loss := ∑ s : Fin m → X, if RIP (column f m s) 1 δ then 0 else weight w s

omit [Fintype X] [Fintype I] [DecidableEq I] in
theorem length (s : Fin m → X) (i : I) :
    ‖column f m s i‖^2 = total (square f i) s / m := by
  have a (j) : ‖column f m s i j‖^2 = square f i (s j) / m := by
    change ‖f i (s j) / √m‖^2 = _
    rw [Real.norm_eq_abs,sq_abs,div_pow,Real.sq_sqrt (by positivity)]
    rfl
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (by positivity)]
  simp_rw [a]
  rw [← sum_div];rfl

omit [Fintype X] in
theorem missed (p : 0 < m) (s : Fin m → X) (q : 0 < K) (d : 0 < δ)
    (h : ¬ RIP (column f m s) 1 δ) :
    1 ≤ ∑ i, fee (square f i) (K^2) δ s := by
  rw [BitSystem.ripTest] at h
  push_neg at h
  obtain ⟨i,a⟩ := h
  have u : (0:ℝ) < m := by positivity
  rw [length,div_sub_one u.ne',abs_div,abs_of_pos u,lt_div_iff₀ u] at a
  apply (pay (square f i) (K^2) δ s (by positivity) d a).trans
  exact single_le_sum (f:=fun j => fee (square f j) (K^2) δ s)
    (fun j _ => add_nonneg (exp_pos _).le (exp_pos _).le) (mem_univ i)

theorem bound (p : 0 < m) (pos : ∀ x, 0 ≤ w x) (massOne : ∑ x, w x = 1)
    (q : 0 < K) (d : 0 < δ) (l : δ < 1)
    (cap : ∀ i x, |f i x| ≤ K) (norm : ∀ i, ∑ x, w x * (f i x)^2 = 1) :
    loss w f δ m ≤ 2 * (Fintype.card I : ℝ) * exp (-(m:ℝ)*δ^2/(8*K^2)) := by
  let g := fun i (s : Fin m → X) => weight w s * fee (square f i) (K^2) δ s
  have a : loss w f δ m ≤ ∑ s, ∑ i, g i s := by
    apply sum_le_sum
    intro s _
    have t : 0 ≤ weight w s := prod_nonneg fun j _ => pos _
    split
    · exact sum_nonneg fun _ _ => mul_nonneg t (add_nonneg (exp_pos _).le (exp_pos _).le)
    · next h =>
        unfold g
        rw [← mul_sum]
        exact le_mul_of_one_le_right t (missed f K δ m p s q d h)
  rw [sum_comm] at a
  apply a.trans
  have b (i) : ∑ s, g i s ≤ 2 * exp (-(m:ℝ)*δ^2/(8*K^2)) := by
    apply price w _ _ _ m pos massOne _ (norm i) (by positivity) d l
    intro x
    exact ⟨sq_nonneg _,sq_le_sq.mpr ((cap i x).trans (le_abs_self _))⟩
  have y := sum_le_sum (s:=univ) (fun i _ => b i)
  rw [sum_const,card_univ,nsmul_eq_mul] at y
  linarith

theorem repair (p : 0 < m) (pos : ∀ x, 0 ≤ w x) (massOne : ∑ x, w x = 1)
    (q : 0 < K) (d : 0 < δ) (l : δ < 1)
    (cap : ∀ i x, |f i x| ≤ K) (norm : ∀ i, ∑ x, w x * (f i x)^2 = 1)
    (γ : ℝ) (b : 0 < γ)
    (size : 8*K^2 / δ^2 * log (2 * (Fintype.card I : ℝ) / γ) ≤ m) :
    loss w f δ m ≤ γ := by
  apply (bound w f K δ m p pos massOne q d l cap norm).trans
  rw [neg_mul,neg_div,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm γ,
    ← div_le_iff₀ b]
  by_cases h : Fintype.card I = 0
  · simpa [h] using (exp_pos ((m:ℝ)*δ^2/(8*K^2))).le
  rw [← Real.log_le_iff_le_exp (by positivity),le_div_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at size
  linarith
end
end Sampling
