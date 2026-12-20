import CircleGrid
open Finset Complex
open scoped ComplexConjugate
namespace CircleGrid
noncomputable section

def window (n : ℕ) (w : ℂ) := ∑ a ∈ range n, w^a
def weight (n : ℕ) (w : ℂ) := ‖window n w‖^2

theorem expand (n k r : ℕ) (w : ℂ) :
    w^k * conj (w^r) * (weight n w : ℂ) =
    ∑ b ∈ range n, ∑ a ∈ range n, w^(k+a) * conj (w^(r+b)) := by
  rw [weight,Complex.ofReal_pow,← Complex.mul_conj',window,map_sum,mul_sum,mul_sum]
  apply sum_congr rfl
  intro b _
  rw [sum_mul,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [pow_add,pow_add,map_mul]
  ring

theorem tally (N n k r : ℕ) (p : k ≤ r) :
    (∑ b ∈ range n, ∑ a ∈ range n, if k+a = r+b then (N:ℂ) else 0)
      = (↑(n-(r-k)):ℂ)*N := by
  calc
    _ = ∑ b ∈ range n, if b < n-(r-k) then (N:ℂ) else 0 := by
      apply sum_congr rfl
      intro b _
      have eq (a : ℕ) : k+a = r+b ↔ a = r-k+b := by omega
      simp_rw [eq]
      rw [sum_ite_eq']
      simp only [mem_range]
      split_ifs <;> first | rfl | omega
    _ = _ := by
      rw [← sum_filter]
      have e : (range n).filter (fun b => b < n-(r-k)) = range (n-(r-k)) := by
        ext b
        simp only [mem_filter,mem_range]
        omega
      rw [e,sum_const,card_range,nsmul_eq_mul]

theorem moment (n k r : ℕ) (p : k ≤ r) (q : r ≤ n) :
    (∑ j ∈ range (2*n), (atGrid (2*n) j)^k * conj ((atGrid (2*n) j)^r) *
        (weight n (atGrid (2*n) j) : ℂ)) = (↑(n-(r-k)):ℂ)*↑(2*n) := by
  simp_rw [expand]
  rw [sum_comm,← tally _ _ _ _ p]
  apply sum_congr rfl
  intro b hb
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [mem_range] at ha hb
  exact ortho (by omega) (by omega)

theorem mass (n : ℕ) :
    (∑ j ∈ range (2*n), weight n (atGrid (2*n) j)) = n * (↑(2*n):ℝ) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul]
  simpa using moment n 0 0 le_rfl (Nat.zero_le _)

theorem derivativeMoment (n k : ℕ) (p : k ≤ n) :
    (∑ j ∈ range (2*n), (atGrid (2*n) j)^k * conj ((atGrid (2*n) j)^n) *
        (weight n (atGrid (2*n) j) : ℂ)) = (k:ℂ)*↑(2*n) := by
  rw [moment n k n p le_rfl,Nat.sub_sub_self p]
end
end CircleGrid
