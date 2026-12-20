import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace Reading
variable {P : Type} (labels : Finset ℕ) (items : P → Finset ℕ)
def covers (s : Finset P) := ∀ j ∈ labels, ∃ p ∈ s, j ∈ items p
def load (w : ℕ → ℕ) (p : P) := ∑ j ∈ labels, if j ∈ items p then w j else 0

theorem packing (s : Finset P) (ok : covers labels items s) (w : ℕ → ℕ)
    (cap : ∀ p ∈ s, load labels items w p ≤ 2) :
    ∑ j ∈ labels,w j ≤ 2*s.card := by
  calc
    _ ≤ ∑ j ∈ labels, ∑ p ∈ s, if j ∈ items p then w j else 0 := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨p,hp,h⟩ := ok j hj
      exact (le_of_eq (if_pos h).symm).trans (Finset.single_le_sum
        (f:=fun p => if j ∈ items p then w j else 0) (fun _ _ => Nat.zero_le _) hp)
    _ = ∑ p ∈ s,load labels items w p := Finset.sum_comm
    _ ≤ ∑ _p ∈ s,(2:ℕ) := Finset.sum_le_sum cap
    _ = _ := by simp [mul_comm]
end Reading
