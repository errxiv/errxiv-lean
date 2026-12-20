import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Lean

namespace TwoAtoms
-- Equiprobable outcomes. One scalar self-adjoint summand suffices.
noncomputable def mean (f : Bool → ℝ) := (f false + f true)/2
noncomputable def X (b : Bool) : ℝ := if b then 1 else -1
noncomputable def tail (t : ℝ) := mean (fun b => if t ≤ |X b| then 1 else 0)
noncomputable def rhs (factor t : ℝ) :=
  factor * Real.exp ((-t^2/2) / (mean (fun b => (X b)^2) + 1*t/3))
theorem separation : mean X = 0 ∧ (∀ b, |X b| ≤ 1) ∧ mean (fun b => (X b)^2) = 1 ∧
    tail 1 = 1 ∧ rhs 1 1 < tail 1 ∧ tail 1 ≤ rhs 2 1 := by
  have h : tail 1 = 1 := by norm_num [tail,mean,X]
  have e (k : ℝ) : rhs k 1 = k * Real.exp (-(3:ℝ)/8) := by norm_num [rhs,mean,X]
  refine ⟨by norm_num [mean,X],fun b => by cases b <;> norm_num [X],
    by norm_num [mean,X],h,?_,?_⟩
  · rw [h,e,one_mul,Real.exp_lt_one_iff]
    norm_num
  · rw [h,e]
    linarith [Real.add_one_le_exp (-(3:ℝ)/8)]
end TwoAtoms
open Lean Elab Command
run_cmd do
  let axs ← collectAxioms `TwoAtoms.separation
  unless axs.all (fun a => [`propext,`Quot.sound,`Classical.choice].contains a) do
    throwError "unexpected axioms"
  IO.println "CHECK TwoAtoms.separation"
