import BitSuccess
open Finset Real Orders MeasureTheory
namespace BitSystem
noncomputable section
variable {r m : ℕ}

theorem frame (x : Label r → ℝ) (i : Label r) :
    (∑ t : Sample r, ψ i t * ∑ j, ψ j t * x j) / (Fintype.card (Sample r):ℝ) = x i := by
  simp_rw [mul_sum,← mul_assoc]
  rw [sum_comm,sum_div]
  simp_rw [← sum_mul,mul_div_right_comm,system,ite_mul]
  simp

theorem impossible (p : 0 < m) (large : 2^m < r)
    [MeasurableSpace (Fin m → Sample r)] (μ : Measure (Fin m → Sample r)) :
    μ {t | RIP (col t) 1 (1/2)} = 0 := by
  have e : {t : Fin m → Sample r | RIP (col t) 1 (1/2)} = ∅ := by
    exact Set.eq_empty_of_subset_empty fun t h => False.elim (blind t p large (1/2) (by norm_num) h)
  rw [e,measure_empty]

theorem shared (C D : ℝ) (m₀ : ℕ) :
    ∃ m r : ℕ, m₀ ≤ m ∧ 0 < m ∧ 2^m < r ∧
      C * (√2)^2 / ((1/2:ℝ)^2) * 1 * (log 1)^2 * log m * log (Fintype.card (Label r)) ≤ m ∧
      D * (√2)^2 / ((1/2:ℝ)^2) * 1 * log (1/(1/2)) ≤ m ∧
      C * (1+(0:ℝ))^2 * (√2)^2 / ((1/2:ℝ)^2) * 1 * (log 1)^2 * log (Fintype.card (Label r)) * log m ≤ m ∧
      (∀ t : Fin m → Sample r, ∃ i, col t i = 0) ∧
      (∀ t : Fin m → Sample r, ¬ RIP (col t) 1 (1/2)) := by
  obtain ⟨k,b⟩ := exists_nat_gt (D * (√2)^2 / ((1/2:ℝ)^2) * 1 * log (1/(1/2)))
  let n := k+m₀+1
  have p : 0 < n := by omega
  refine ⟨n,2^n+1,by omega,p,by omega,by simp,b.le.trans (Nat.cast_le.mpr (by omega)),
    by simp,?_,fun u => blind u p (by omega) _ (by norm_num)⟩
  intro t
  by_contra! h
  have e := (capacity (r:=2^n+1) p).mp ⟨t,h⟩
  omega
end
end BitSystem
