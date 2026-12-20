import SpecMass
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

-- Speculative sampling: Leviathan et al. 2023; Chen et al. 2023.
namespace Chen

section
variable {ι : Type*} (s : Finset ι) (target draft : ι → ℝ)
variable (ht : ∑ x ∈ s, target x = 1) (hd : ∑ x ∈ s, draft x = 1)
variable {x : ι} (hx : x ∈ s)

noncomputable def rejectionProb : ℝ :=
  1 - SpecMass.totalAccept s target draft

include ht hd in
theorem rejectionProb_eq_totalResidual :
    rejectionProb s target draft = SpecMass.totalResidual s target draft := by
  have h := SpecMass.totalAccept_add_totalResidual s target draft ht
  unfold rejectionProb SpecMass.totalAccept at *
  linarith

noncomputable def residualWeight (x : ι) : ℝ :=
  SpecMass.residual (target x) (draft x)

noncomputable def resampleWeight (x : ι) : ℝ :=
  if SpecMass.totalResidual s target draft = 0 then 0
  else residualWeight target draft x / SpecMass.totalResidual s target draft

include ht hd hx in
theorem resampleWeight_mul_rejectionProb :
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

include ht hd hx in
theorem single_token_recovery :
    SpecMass.acceptMass (target x) (draft x) +
      rejectionProb s target draft * resampleWeight s target draft x =
      target x := by
  rw [mul_comm, resampleWeight_mul_rejectionProb s target draft ht hd hx]
  exact SpecMass.accept_add_residual (target x) (draft x)

end
end Chen
