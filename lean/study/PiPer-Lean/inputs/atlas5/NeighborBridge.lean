import NeighborNorm
import Blocks
open Finset Blocks
namespace NeighborMass
noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (f : I → Finset J) (k : ℕ) (d : ℕ) (ε : ℝ)
theorem common (reg : ∀ i, (f i).card = d) (ex : expands f k ((1-ε)*d))
    (x : I → ℝ) (p : (supp x).card ≤ k) :
    (1-2*ε)*d*(∑ i,|x i|) ≤ (∑ j, |row f univ x j|) ∧
    (∑ j, |row f univ x j|) ≤ d*(∑ i,|x i|) := by
  have eq : row f (supp x) x = row f univ x := by
    ext j
    apply sum_subset (subset_univ _)
    intro i _ hi
    have t : x i = 0 := by simpa [Blocks.mem] using hi
    simp [t]
  have l : (∑ i ∈ supp x,|x i|) = ∑ i,|x i| := by
    apply sum_subset (subset_univ _)
    intro i _ hi
    simpa [Blocks.mem] using hi
  have r := rip f k d ε reg ex _ p x
  rwa [eq,l] at r

theorem recover (reg : ∀ i, (f i).card = d) (ex : expands f (3*k) ((1-ε)*d))
    (pd : 0 < d) (le : ε < 1/2) (x y : I → ℝ)
    (p : (supp x).card ≤ k) (q : (supp y).card ≤ 2*k)
    (e : row f univ x = row f univ y) : x = y := by
  have sub : supp (x-y) ⊆ supp x ∪ supp y := by
    intro i hi
    by_contra bad
    simp only [mem_union,Blocks.mem,not_or,not_not] at bad
    exact (Blocks.mem _ i).mp hi (by simp [bad.1,bad.2])
  have size := (card_le_card sub).trans (card_union_le _ _)
  have r := (common f (3*k) d ε reg ex (x-y) (by omega)).1
  have z (j : J) : row f univ (x-y) j = 0 := by
    have v : row f univ (x-y) j = row f univ x j - row f univ y j := by
      unfold row
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      simp [ite_sub_ite]
    rw [v,e,sub_self]
  simp only [z,abs_zero,sum_const_zero] at r
  have u : 0 < (1 - 2*ε)*d := mul_pos (by linarith) (by positivity)
  funext i
  have l : |(x-y) i| ≤ ∑ j,|(x-y) j| := single_le_sum (f:=fun j => |(x-y) j|) (fun _ _ => abs_nonneg _) (mem_univ i)
  by_contra h
  have a := mul_pos u (lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr h)) l)
  exact (not_lt.mpr r) a
end
end NeighborMass
