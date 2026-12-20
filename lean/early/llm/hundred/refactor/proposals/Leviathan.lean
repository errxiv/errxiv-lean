import SpecMass

-- Leviathan et al. 2023, Alg. 1: accept with prob min 1 (p/q); q = 0 gives mass 0.
-- Pointwise only: the vocabulary-level totals live in SpecMass.
namespace Leviathan

noncomputable def acceptFactor (p q : ℝ) : ℝ := min 1 (p / q)

noncomputable def acceptedJoint (p q : ℝ) : ℝ :=
  if q = 0 then 0 else q * acceptFactor p q

theorem acceptedJoint_eq_acceptMass_of_pos {p q : ℝ} (hq : 0 < q) :
    acceptedJoint p q = SpecMass.acceptMass p q := by
  rw [acceptedJoint, if_neg hq.ne', acceptFactor, SpecMass.acceptMass,
    min_mul_of_pos_right hq, mul_one, mul_div_cancel₀ p hq.ne']

theorem acceptedJoint_zero (p : ℝ) : acceptedJoint p 0 = 0 := by
  simp [acceptedJoint]

theorem acceptedJoint_eq_acceptMass {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    acceptedJoint p q = SpecMass.acceptMass p q := by
  rcases hq.eq_or_lt with h | h
  · subst h
    rw [acceptedJoint_zero, SpecMass.acceptMass, min_eq_right hp]
  · exact acceptedJoint_eq_acceptMass_of_pos h

theorem target_recovery {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    acceptedJoint p q + SpecMass.residual p q = p := by
  rw [acceptedJoint_eq_acceptMass hp hq]
  exact SpecMass.accept_add_residual p q

end Leviathan
