import PaperCore
import IndependentCase
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Lean
private noncomputable def zMass (T : Finset ℕ) (z : ℕ → ℝ) : ℝ := ∑ i ∈ T, Real.exp (z i)
private noncomputable def coordinate (T : Finset ℕ) (z v : ℕ → ℝ) : ℝ :=
  ∑ i ∈ T, (Real.exp (z i) / zMass T z) * v i
private def target : Prop := ∀ (A B : Finset ℕ) (_ : Disjoint A B) (_ : A.Nonempty)
    (_ : B.Nonempty) (z v : ℕ → ℝ),
    coordinate (A ∪ B) z v =
    (coordinate A z v * Real.exp (Real.log (zMass A z))
      + coordinate B z v * Real.exp (Real.log (zMass B z))) /
    (Real.exp (Real.log (zMass A z)) + Real.exp (Real.log (zMass B z)))
example : target := @Hydragen.hydragen_prefixSuffix
example : target := @HydragenIndependent.attention_prefixSuffix
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let a ← getConstInfo `Hydragen.hydragen_prefixSuffix
  let b ← getConstInfo `HydragenIndependent.attention_prefixSuffix
  unless Kernel.isDefEqGuarded env {} a.type b.type do throwError "type mismatch"
  for n in [a.name,b.name] do
    let axs ← collectAxioms n
    unless axs.all (fun x => [`propext,`Quot.sound,`Classical.choice].contains x) do
      throwError "unexpected axiom"
  let refs := (a.value?.map (·.getUsedConstants)).getD #[]
  unless refs.contains `Attention.mass_pos do throwError "missing proof reuse"
  IO.println ("direct proof link: Attention.mass_pos")
