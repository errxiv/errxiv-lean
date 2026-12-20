import SpecMass
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

-- Leviathan et al., Appendix A.1, PDF page 11: paper p = target, q = draft.
-- Only the actual acceptance rule and target recovery; sums live in Chen.

namespace Leviathan

noncomputable def acceptFactor (p q : ℝ) : ℝ := min 1 (p / q)

-- Accepted mass of the paper's rule, zero draft handled separately.
noncomputable def acceptedJoint (p q : ℝ) : ℝ :=
  if q = 0 then 0 else q * acceptFactor p q

theorem acceptedJoint_eq_acceptMass_of_pos {p q : ℝ} (hq : 0 < q) :
    acceptedJoint p q = SpecMass.acceptMass p q := by
  have hne : q ≠ 0 := ne_of_gt hq
  unfold acceptedJoint acceptFactor SpecMass.acceptMass
  rw [if_neg hne]
  rcases le_total p q with h | h
  · have hr : p / q ≤ 1 := by
      rw [div_le_one hq]
      exact h
    rw [min_eq_right hr, min_eq_left h]
    field_simp
  · have hr : 1 ≤ p / q := by
      rw [le_div_iff₀ hq]
      ring_nf
      exact h
    rw [min_eq_left hr, min_eq_right h]
    field_simp

theorem acceptedJoint_zero (p : ℝ) : acceptedJoint p 0 = 0 := by
  simp [acceptedJoint]

-- Both masses nonnegative: hp gives min p 0 = 0, hq gives the positive branch.
theorem acceptedJoint_eq_acceptMass {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    acceptedJoint p q = SpecMass.acceptMass p q := by
  rcases eq_or_lt_of_le hq with h | h
  · subst h
    rw [acceptedJoint_zero]
    simp [SpecMass.acceptMass, min_eq_right hp]
  · exact acceptedJoint_eq_acceptMass_of_pos h

theorem target_recovery {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    acceptedJoint p q + SpecMass.residual p q = p := by
  rw [acceptedJoint_eq_acceptMass hp hq]
  exact SpecMass.accept_add_residual p q

end Leviathan
