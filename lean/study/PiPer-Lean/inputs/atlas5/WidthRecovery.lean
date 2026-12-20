import WidthScale
open Module Real MeasureTheory
namespace WidthCap
noncomputable section
variable {m n : ℕ}
def least (A : V n →ₗ[ℝ] V m) (k : Fin n) :=
  ∀ z, A z = A (EuclideanSpace.single k 1) → normOne (EuclideanSpace.single k 1) ≤ normOne z
theorem miss (k : Fin n) (A : V n →ₗ[ℝ] V m) (x : V n) (h : A x = 0)
    (d : dist x (EuclideanSpace.single k 1) < 1/(n:ℝ)) : ¬ least A k := by
  let e : V n := EuclideanSpace.single k 1
  have v : normOne e = 1 := by
    unfold normOne
    rw [Finset.sum_eq_single k]
    · simp [e]
    · intro j _ ne
      simp [e,EuclideanSpace.single_apply,ne,Ne.symm ne]
    · simp
  have u : normOne (e-x) ≤ ∑ _i : Fin n, dist x e := by
    apply Finset.sum_le_sum
    intro i _
    rw [dist_comm,dist_eq_norm,← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (e-x) i
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at u
  have p : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_le k.val).trans_lt k.isLt
  have b : (n:ℝ) * dist x e < 1 := (lt_div_iff₀' p).mp d
  intro l
  have y : normOne e ≤ normOne (e-x) := l (e-x) (by rw [map_sub,h,sub_zero])
  linarith
theorem dim (A : V n →ₗ[ℝ] V m) : n-m ≤ finrank ℝ (LinearMap.ker A) := by
  have h := A.finrank_range_add_finrank_ker
  have l := A.range.finrank_le
  rw [finrank_euclideanSpace_fin] at h l
  omega
theorem sparse (m n : ℕ) (h : m < n) (p : 0 < m) (a : ℝ) (u : 2 ≤ limit m n (a/2)) :
    1 < a^2/4 * ((m:ℝ)/(1+log ((n:ℝ)/m))) := by
  have mp : (0:ℝ) < m := by exact_mod_cast p
  have np : (m:ℝ) < n := by exact_mod_cast h
  have g := log_nonneg ((one_le_div mp).mpr np.le)
  have q : 0 < 1+log ((n:ℝ)/m) := by linarith
  rw [limit] at u
  have r := pow_le_pow_left₀ (by norm_num) ((le_div_iff₀ (sqrt_pos.mpr q)).mp u) 2
  rw [mul_pow,Real.sq_sqrt q.le,mul_pow,Real.sq_sqrt mp.le,div_pow] at r
  rw [← mul_div_assoc,lt_div_iff₀ q]
  linarith
theorem recovery (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (N : ℕ) :
    ∃ m n : ℕ, N < m ∧ m < n ∧ 1 < a^2/4 * ((m:ℝ)/(1+log ((n:ℝ)/m))) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (A : Ω → V n →ₗ[ℝ] V m), invariant μ (fun w => LinearMap.ker (A w)) →
        ∀ (k : Fin n) (S : Set Ω), MeasurableSet S → (∀ w ∈ S, least (A w) k) →
          μ.real S < 1 - exp (-b*((n:ℝ)-m)) := by
  obtain ⟨m,n,lt,d,p,h⟩ := choose (a/2) b (by positivity) hb N
  refine ⟨m,n,lt,d,sparse m n d ((Nat.zero_le N).trans_lt lt) a p,?_⟩
  intro Ω inst μ prob A inv k S ms sub
  let Y w := LinearMap.ker (A w)
  have i : close Y (EuclideanSpace.single k 1) ⊆ Sᶜ := by
    rintro w ⟨x,hx,_,j⟩ hw
    exact miss k (A w) x hx j (sub w hw)
  have t := measureReal_mono (μ := μ) i
  rw [measureReal_compl ms,measureReal_univ_eq_one] at t
  have z := cap μ Y m d (fun w => dim (A w)) (same μ Y inv) _
    (by simp : ‖EuclideanSpace.single k (1:ℝ)‖ = 1)
  by_contra! c
  have r : μ.real (close Y (EuclideanSpace.single k 1)) ≤ exp (-b*((n:ℝ)-m)) := by linarith
  exact (not_le.mpr h) (z.trans (mul_le_mul_of_nonneg_left r (by positivity)))
end
end WidthCap
