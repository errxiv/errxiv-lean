import BlockProof
import Exponent
open SmallP Capacity
namespace BlockLink
noncomputable section
variable {I E H : Type} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
variable (B : (I → E) →L[ℝ] H) (k : ℕ)
def full := ∀ s : Finset I, s.card = k →
    Recovery.NSP (BlockProof.addA B) (fun _ v => ‖v‖) s
theorem enough (hk : k ≤ Fintype.card I) : BlockProof.gap B k ↔ full B k := by
  constructor
  · exact fun h s e => h s e.le
  · intro h
    apply (BlockProof.halfRule B k).mpr
    intro s hs x hx ne
    obtain ⟨t,st,_,e⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ s) hs hk
    have a := (Recovery.nsp_iff_belowHalf _ _ t).mp (h t e) x hx ne
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg st (fun i _ _ => norm_nonneg (x i))) (by norm_num : (0:ℝ) ≤ 2)) a

variable (A : (I → ℝ) →L[ℝ] H)
omit [DecidableEq I] in
theorem axis : BlockProof.half A k ↔ Capacity.half A k 1 := by
  have m (s : Finset I) (x : I → ℝ) :
      Recovery.mass (fun _ v => ‖v‖) s x = mass 1 x s := by
    simp [Recovery.mass,mass,Real.norm_eq_abs]
  constructor
  · intro h x a b s u
    rw [← m,← m]
    exact h s u x a b
  · intro h s u x a b
    rw [m,m]
    exact h x a b s u
theorem singleton : BlockProof.unique A k ↔ exactQ A k 1 :=
  (BlockProof.gapRule _ _).trans ((BlockProof.halfRule _ _).trans
    ((axis _ _).trans ((halfRule _ _ _).symm.trans
      ((nullClassification _ _ one_pos le_rfl).symm.trans (normRule _ _ one_pos)))))
theorem restriction (p : ℝ) (hp : 0 < p) (p1 : p ≤ 1) :
    BlockProof.unique A k → exactQ A k p :=
  fun h => (allRule _ _ _ one_pos le_rfl).mp ((singleton _ _).mp h) p hp p1

theorem strictBridge : BlockProof.stable sensor 1 ∧ ¬ BlockProof.unique sensor 1 := by
  refine ⟨?_,fun h => ?_⟩
  · apply (BlockProof.difference _ _).mp
    apply BlockProof.compactRule
    apply (BlockProof.sparkRule _ _).mp
    exact separation.2.2
  · have a := (singleton _ _).mp h
    have b := (exponent _ one_pos le_rfl).mp a
    norm_num at b
end
end BlockLink
