import ReverseTV

/- Five conditional propositions for one fixed problem.  Edges below are
   bidirectional conversion rules, not evidence that any predicate holds. -/
namespace Orbit
open ReverseTV
variable {n : ℕ} {F : Type} [AddCommGroup F]
variable (w : Coeff n) (hw : ∀ i, 0 < w i) (B : Coeff n →+ F) (S : Finset (Fin n))

def WUnique := Recovery.Unique B (penalty w) S
def WNull := Recovery.NSP B (penalty w) S
def WHalf := Recovery.BelowHalf B (penalty w) S
def TVUnique := Variation.Exact (aug w B) S
def TVNull := Variation.Gap (aug w B) S

theorem halfEdge : WNull w B S ↔ WHalf w B S :=
  Recovery.nsp_iff_belowHalf B (penalty w) S

include hw
theorem weightedEdge : WUnique w B S ↔ WNull w B S :=
  Recovery.weighted S B w (fun i => (hw i).le)
theorem objectiveEdge : WUnique w B S ↔ TVUnique w B S :=
  objective w hw B S
theorem kernelEdge : WNull w B S ↔ TVNull w B S :=
  kernel w hw B S

end Orbit

open Lean Elab Command Meta
run_cmd do
  for name in [`Orbit.weightedEdge, `Orbit.halfEdge, `Orbit.objectiveEdge, `Orbit.kernelEdge] do
    let info ← getConstInfo name
    let axs ← collectAxioms name
    unless axs.all (fun a => [`propext, `Quot.sound, `Classical.choice].contains a) do
      throwError "unapproved axioms: {axs}"
    liftTermElabM do
      forallTelescope info.type fun _ body => do
        unless body.isAppOfArity ``Iff 2 do throwError "expected iff"
        let left := body.getAppArgs[0]!
        let right := body.getAppArgs[1]!
        unless left.getAppArgs == right.getAppArgs do throwError "different arguments"
        let some a := left.getAppFn.constName? | throwError "missing left"
        let some b := right.getAppFn.constName? | throwError "missing right"
        IO.println s!"IFF {name} {a} {b}"
