import CircleMoment
open Finset Complex
open scoped ComplexConjugate
namespace CircleGrid
noncomputable section
variable (n : ℕ) (c : ℕ → ℂ)
def poly (z : ℂ) := ∑ k ∈ range (n+1), c k * z^k
def slope (z : ℂ) := ∑ k ∈ range (n+1), c k * ((k:ℂ) * z^(k-1))

theorem derivative (z : ℂ) : HasDerivAt (poly n c) (slope n c z) z :=
  HasDerivAt.sum fun k _ => (hasDerivAt_pow k z).const_mul (c k)

theorem analytic : Differentiable ℂ (slope n c) := by
  unfold slope
  exact Differentiable.sum fun k _ =>
    (differentiable_const (c k)).mul ((differentiable_const (k:ℂ)).mul (differentiable_id.pow (k-1)))

theorem sample (z : ℂ) :
    (∑ j ∈ range (2*n), poly n c (z * atGrid (2*n) j) * conj (atGrid (2*n) j ^ n)
          * (weight n (atGrid (2*n) j) : ℂ)) = z * slope n c z * ↑(2*n) := by
  unfold poly slope
  simp_rw [sum_mul]
  rw [sum_comm,mul_sum,sum_mul]
  apply sum_congr rfl
  intro k hk
  have p : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  have h := derivativeMoment n k p
  calc
    _ = (c k*z^k) * (∑ j ∈ range (2*n), (atGrid (2*n) j)^k * conj (atGrid (2*n) j ^ n)
            * (weight n (atGrid (2*n) j) : ℂ)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [mul_pow]
      ring
    _ = _ := by
      rw [h]
      cases k with
      | zero => simp
      | succ l => rw [Nat.add_sub_cancel,pow_succ];ring

theorem boundary (M : ℝ) (h : ∀ w : ℂ, ‖w‖ = 1 → ‖poly n c w‖ ≤ M)
    (z : ℂ) (hz : ‖z‖ = 1) : ‖slope n c z‖ ≤ n*M := by
  by_cases hn : n = 0
  · simp [slope,hn]
  have pos : (0:ℝ) < ↑(2*n) := by positivity
  apply le_of_mul_le_mul_right _ pos
  have r := norm_sum_le (range (2*n))
    (fun j => poly n c (z*atGrid (2*n) j) * conj (atGrid (2*n) j ^ n) *
      (weight n (atGrid (2*n) j) : ℂ))
  rw [sample,norm_mul,norm_mul,hz,one_mul,Complex.norm_natCast] at r
  refine r.trans ?_
  calc
    _ ≤ ∑ j ∈ range (2*n), M * weight n (atGrid (2*n) j) := by
      apply sum_le_sum
      intro j _
      have e : 0 ≤ weight n (atGrid (2*n) j) := sq_nonneg _
      rw [norm_mul,norm_mul,Complex.norm_conj,norm_pow,unit,one_pow,mul_one,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg e]
      exact mul_le_mul_of_nonneg_right (h _ (by rw [norm_mul,hz,unit,one_mul])) e
    _ = _ := by rw [← mul_sum,mass];ring

theorem disk (M : ℝ) (h : ∀ w : ℂ, ‖w‖ = 1 → ‖poly n c w‖ ≤ M)
    (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖deriv (poly n c) z‖ ≤ n*M := by
  rw [(derivative n c z).deriv]
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (U := Metric.ball (0:ℂ) 1) Metric.isBounded_ball (analytic n c).diffContOnCl
  · rw [frontier_ball _ one_ne_zero]
    exact fun w hw => boundary n c M h w (mem_sphere_zero_iff_norm.mp hw)
  · rwa [closure_ball _ one_ne_zero,Metric.mem_closedBall,dist_zero_right]
end
end CircleGrid
