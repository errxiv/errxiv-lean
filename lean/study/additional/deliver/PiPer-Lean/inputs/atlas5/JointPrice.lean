import JointBasis
open Finset
namespace JointLocal
noncomputable section
def basis : Finset Atom := {.globalU,.gram}
theorem minimum (s : Finset Atom) (h : generates s) : 2 ≤ s.card :=
  le_trans (show 2 ≤ basis.card by decide) (card_le_card (pair.2 s h))
theorem unique (s : Finset Atom) (h : generates s) (b : s.card ≤ 2) : s = basis :=
  (Finset.eq_of_subset_of_card_le (show basis ⊆ s from pair.2 s h)
     (b.trans (by decide : 2 ≤ basis.card))).symm
theorem price (c : Atom → ℝ) (p : ∀ j, 0 ≤ c j) :
    generates basis ∧ (∑ j ∈ basis,c j) = c .globalU+c .gram ∧
    ∀ s : Finset Atom, generates s → c .globalU+c .gram ≤ ∑ j ∈ s,c j := by
  have e : (∑ j ∈ basis,c j) = c .globalU+c .gram := by simp [basis]
  refine ⟨pair.1,e,fun s h => ?_⟩
  rw [← e]
  exact sum_le_sum_of_subset_of_nonneg (pair.2 s h) (fun i _ _ => p i)
end
end JointLocal
