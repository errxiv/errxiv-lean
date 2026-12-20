import SpecMass
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

-- Chen et al., Theorem 1, PDF page 10: paper q = target, p = draft
-- (letters reversed w.r.t. Leviathan). Finite vocabulary, single token.

namespace Chen

-- Common roles: target first, draft second.
noncomputable def rejectionProb {ι : Type*}
    (s : Finset ι) (target draft : ι → ℝ) : ℝ :=
  1 - SpecMass.totalAccept s target draft

-- Normalized masses give total rejection = sum of positive residuals.
theorem rejectionProb_eq_totalResidual {ι : Type*}
    (s : Finset ι) (target draft : ι → ℝ)
    (ht : ∑ x ∈ s, target x = 1) (hd : ∑ x ∈ s, draft x = 1) :
    rejectionProb s target draft = SpecMass.totalResidual s target draft := by
  have h := SpecMass.totalAccept_add_totalResidual s target draft ht
  unfold rejectionProb SpecMass.totalAccept at *
  linarith

noncomputable def residualWeight {ι : Type*}
    (target draft : ι → ℝ) (x : ι) : ℝ :=
  SpecMass.residual (target x) (draft x)

-- Zero total residual gets weight 0; no division by zero.
noncomputable def resampleWeight {ι : Type*}
    (s : Finset ι) (target draft : ι → ℝ) (x : ι) : ℝ :=
  if SpecMass.totalResidual s target draft = 0 then 0
  else residualWeight target draft x / SpecMass.totalResidual s target draft

theorem resampleWeight_mul_rejectionProb {ι : Type*}
    (s : Finset ι) (target draft : ι → ℝ)
    (ht : ∑ x ∈ s, target x = 1) (hd : ∑ x ∈ s, draft x = 1)
    {x : ι} (hx : x ∈ s) :
    resampleWeight s target draft x * rejectionProb s target draft =
      SpecMass.residual (target x) (draft x) := by
  rw [rejectionProb_eq_totalResidual s target draft ht hd]
  unfold resampleWeight residualWeight
  by_cases hz : SpecMass.totalResidual s target draft = 0
  · rw [if_pos hz, zero_mul]
    exact (SpecMass.residual_eq_zero_of_totalResidual_eq_zero
      s target draft hx hz).symm
  · rw [if_neg hz]
    field_simp

-- Page-10 recovery: accepted mass + rejection * resampling = target.
theorem single_token_recovery {ι : Type*}
    (s : Finset ι) (target draft : ι → ℝ)
    (ht : ∑ x ∈ s, target x = 1) (hd : ∑ x ∈ s, draft x = 1)
    {x : ι} (hx : x ∈ s) :
    SpecMass.acceptMass (target x) (draft x) +
      rejectionProb s target draft * resampleWeight s target draft x =
      target x := by
  have hres := resampleWeight_mul_rejectionProb s target draft ht hd hx
  rw [mul_comm, hres]
  exact SpecMass.accept_add_residual (target x) (draft x)

end Chen
