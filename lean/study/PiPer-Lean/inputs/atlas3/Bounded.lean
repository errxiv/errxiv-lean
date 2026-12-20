import Fejer
open Filter Topology RealSpace
open scoped RealInnerProductSpace

namespace Averages
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
noncomputable def center (x : ℕ → H) (n : ℕ) :=
  (1/((n:ℝ)+1)) • ∑ i ∈ Finset.range (n+1), x (i+1)

theorem centerBound (x : ℕ → H) (B : ℝ) (h : ∀ n, ‖x n‖ ≤ B) (n : ℕ) :
    ‖center x n‖ ≤ B := by
  have p : (0:ℝ) < n + 1 := by positivity
  unfold center
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 1/((n:ℝ)+1))]
  have le := (norm_sum_le (Finset.range (n+1)) (fun i => x (i+1))).trans
    (Finset.sum_le_sum (g:=fun _ => B) (fun i _ => h (i+1)))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ] at le
  rw [one_div,inv_mul_le_iff₀ p]
  exact le

variable (P : H → H) (L : Lip P) (x : ℕ → H) (step : ∀ n, x (n+1) = P (x n))
include L step
theorem defect (y : H) (n : ℕ) :
    ‖P y-y‖^2 ≤ (1/((n:ℝ)+1))*‖x 0-y‖^2 + 2*(‖center x n-y‖ * ‖P y-y‖) := by
  have onestep (i : ℕ) : ‖x (i+1)-y‖^2 - ‖x i-y‖^2 ≤
      2*(⟪x (i+1),P y-y⟫-⟪y,P y-y⟫) - ‖P y-y‖^2 := by
    have le := pow_le_pow_left₀ (norm_nonneg _) (L (x i) y) 2
    rw [← step] at le
    have e := norm_sub_sq_real (x (i+1)-y) (P y-y)
    rw [sub_sub_sub_cancel_right,inner_sub_left] at e
    linarith
  have sum := Finset.sum_le_sum (s:=Finset.range (n+1)) (fun i _ => onestep i)
  rw [Finset.sum_range_sub (fun i => ‖x i-y‖^2),Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_sub_distrib,← sum_inner,Finset.sum_const,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,nsmul_eq_mul,Nat.cast_succ] at sum
  have p : (0:ℝ) < n + 1 := by positivity
  have bound := (le_abs_self _).trans (abs_real_inner_le_norm (center x n-y) (P y-y))
  suffices h : ‖P y-y‖^2 ≤ (1/((n:ℝ)+1))*‖x 0-y‖^2 + 2*⟪center x n-y,P y-y⟫ by
    linarith
  unfold center
  rw [inner_sub_left,real_inner_smul_left,← mul_le_mul_iff_of_pos_left p]
  field_simp
  linarith [sq_nonneg ‖x (n+1)-y‖]

theorem clusterFixed (y : H) (φ : ℕ → ℕ) (up : StrictMono φ)
    (t : Tendsto (center x ∘ φ) atTop (𝓝 y)) : P y = y := by
  have r := (tendsto_one_div_add_atTop_nhds_zero_nat).comp up.tendsto_atTop
  have v := (r.mul_const (‖x 0-y‖^2)).add
    (((t.sub_const y).norm.mul_const ‖P y-y‖).const_mul 2)
  have le := le_of_tendsto_of_tendsto (tendsto_const_nhds (x:=‖P y-y‖^2)) v
    (Eventually.of_forall fun n => defect P L x step y (φ n))
  simp only [zero_mul,sub_self,norm_zero,mul_zero,zero_add] at le
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))

theorem fixed [FiniteDimensional ℝ H] (B : ℝ) (h : ∀ n, ‖center x n‖ ≤ B) :
    ∃ y, P y = y := by
  letI := FiniteDimensional.proper_real H
  have ball (i : ℕ) : center x i ∈ Metric.closedBall (0:H) B := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact h i
  obtain ⟨y,_,φ,u,t⟩ := (isCompact_closedBall _ _).tendsto_subseq ball
  exact ⟨y,clusterFixed P L x step y φ u t⟩
end Averages
