import Draft
import Lean

open P004.OnlineSoftmax
namespace Reverse

-- Singleton block, empty second block. Neither specialization requires
-- a nonempty second block or a probability distribution.
theorem fromMerge (a m m' : ℝ) :
    Real.exp (a - m) * Real.exp (m - m') = Real.exp (a - m') := by
  simpa [weightedExp] using
    weightedExp_merge {0} ∅ (by simp) (fun _ => a) (fun _ => 1) m 0 m'

-- RAG's formal identity permits arbitrary real scores and weights, Z = 1.
theorem fromRag (a m m' : ℝ) :
    Real.exp (a - m) * Real.exp (m - m') = Real.exp (a - m') := by
  simpa [sub_sub_sub_cancel_right] using
    P004.RagToken.rag_token_merge {0} ∅ (by simp)
      (fun _ => a - m') (fun _ => 1) (m - m') 0 1

open Lean Elab Command
run_cmd do
  let target ← getConstInfo `P004.OnlineSoftmax.exp_rescale
  for (derived, parent) in [(`Reverse.fromMerge, `P004.OnlineSoftmax.weightedExp_merge),
      (`Reverse.fromRag, `P004.RagToken.rag_token_merge)] do
    let term ← getConstInfo derived
    unless Kernel.isDefEqGuarded (← getEnv) {} target.type term.type do
      throwError "wrong target"
    let refs := term.value!.getUsedConstants
    unless refs.contains parent && !refs.contains target.name do throwError "invalid link"
    let axs ← collectAxioms derived
    unless axs.all (fun a => [`propext, `Quot.sound, `Classical.choice].contains a) do
      throwError "unexpected axioms {axs}"
    IO.println s!"REVERSE {target.name} {parent}"

end Reverse
