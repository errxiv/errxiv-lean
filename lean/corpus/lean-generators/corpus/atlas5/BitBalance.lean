import BitCode
open Finset Orders Real
namespace BitSystem
noncomputable section
variable {r m : ℕ} (t : Fin m → Sample r) (δ : ℝ)

def differing (i j : Fin r) := (univ.filter fun k => code t i k ≠ code t j k).card
def spread := ∀ i j, i ≠ j → |2 * (differing t i j : ℝ) - m| ≤ δ * m
def sign (i : Fin r) (k : Fin m) : ℝ := if code t i k then -1 else 1
def agreement := ∀ i j, i ≠ j → |∑ k, sign t i k * sign t j k| ≤ δ * m

theorem column (p : 0 < m) (i : Label r) :
    ‖col t i‖ ^ 2 = 2 * (differing t i.val.1 i.val.2 : ℝ) / m := by
  have f (k) : ‖col t i k‖ ^ 2 =
      (2:ℝ)*(if code t i.val.1 k ≠ code t i.val.2 k then 1 else 0) / m := by
    change ‖ψ i (t k) / √m‖^2 = _
    rw [Real.norm_eq_abs,sq_abs,div_pow,Real.sq_sqrt (by positivity),power]
    by_cases b : (t k).1 i.val.1 = (t k).1 i.val.2 <;> simp [code,b]
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (by positivity)]
  simp_rw [f]
  rw [← sum_div,← mul_sum,sum_boole]
  rfl

theorem exactRule (p : 0 < m) : RIP (col t) 1 δ ↔ spread t δ := by
  have l : (0:ℝ) < m := by positivity
  have c (i : Label r) : |‖col t i‖^2-1| ≤ δ ↔
      |2 * (differing t i.val.1 i.val.2 : ℝ) - m| ≤ δ * m := by
    rw [column t p,div_sub_one l.ne',abs_div,abs_of_pos l,div_le_iff₀ l]
  rw [ripTest]
  exact ⟨fun h i j e => (c ⟨(i,j),e⟩).mp (h _),fun h i => (c i).mpr (h _ _ i.property)⟩

theorem correlation (i j : Fin r) :
    (∑ k, sign t i k * sign t j k) = m - 2 * (differing t i j : ℝ) := by
  have f (k) : sign t i k * sign t j k =
      (1:ℝ) - 2 * (if code t i k ≠ code t j k then 1 else 0) := by
    unfold sign
    cases code t i k <;> cases code t j k <;> norm_num
  simp_rw [f]
  rw [sum_sub_distrib,← mul_sum,sum_boole]
  simp [differing]

theorem dual : spread t δ ↔ agreement t δ := by
  unfold agreement
  simp_rw [correlation,abs_sub_comm (m:ℝ)]
  rfl

theorem defeat (C D : ℝ) (m₀ : ℕ) :
    ∃ m r : ℕ, m₀ ≤ m ∧ 0 < m ∧
      C * (√2)^2 / ((1/2:ℝ)^2) * 1 * (log 1)^2 * log m * log (Fintype.card (Label r)) ≤ m ∧
      D * (√2)^2 / ((1/2:ℝ)^2) * 1 * log (1/(1/2)) ≤ m ∧
      ∀ u : Fin m → Sample r, ¬ RIP (col u) 1 (1/2) := by
  obtain ⟨k,b⟩ := exists_nat_gt (D * (√2)^2 / ((1/2:ℝ)^2) * 1 * log (1/(1/2)))
  let n := k+m₀+1
  have p : 0 < n := by omega
  exact ⟨n,2^n+1,by omega,p,by simp,b.le.trans (Nat.cast_le.mpr (by omega)),
    fun u => blind u p (by omega) _ (by norm_num)⟩
end
end BitSystem
