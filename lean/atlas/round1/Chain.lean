import Cross
import Truncated
import Lean

namespace Chain
open Positive Sparse Cross
variable {I F : Type} [Fintype I] [DecidableEq I] [AddCommGroup F]
variable (A : (I → ℝ) →+ F) (k : ℕ)

def constrained := ∀ S : Finset I, S.card ≤ k → restricted A S
def unrestricted := ∀ S : Finset I, S.card ≤ k → free A S
def uniquePositive := ∀ S : Finset I, S.card ≤ k → determined A S
def negativeCount := countNeg A k
def injectiveSparse := identifies A k
def noShortKernel := threshold A k
def exactDecoder := ∃ D : F → (I → ℝ), ∀ x, (supp x).card ≤ k → D (A x) = x

theorem signRule (p : preserves A) : constrained A k ↔ unrestricted A k :=
  forall_congr' fun S => imp_congr_right fun _ => bridge A S p
omit [DecidableEq I] in
theorem uniqueRule (p : preserves A) : constrained A k ↔ uniquePositive A k :=
  forall_congr' fun S => imp_congr_right fun _ => restricted_iff_determined A S p
theorem countRule : negativeCount A k ↔ uniquePositive A k := count_iff A k
theorem injectRule : negativeCount A k → injectiveSparse A k := count_identifies A k
theorem sparkRule : injectiveSparse A k ↔ noShortKernel A k := spark A k
omit [DecidableEq I] in
theorem decoderRule : exactDecoder A k ↔ injectiveSparse A k := decoder A k

theorem not_converse : preserves B ∧ injectiveSparse B 1 ∧ ¬ negativeCount B 1 := by
  obtain ⟨p,i,bad⟩ := boundary
  exact ⟨p,i,fun H => bad ((count_free B 1 p).mp H {0} (by simp))⟩
end Chain

open Lean Elab Command Meta
run_cmd do
  let edges := [`Chain.signRule,`Chain.uniqueRule,`Chain.countRule,`Chain.injectRule,
                `Chain.sparkRule,`Chain.decoderRule]
  let checks := [`Positive.restricted_iff_determined,`Positive.determined_iff_escapes,
    `Positive.free_iff_signedGap,`Positive.escapes_to_gap,`Positive.bridge,`Positive.separation,
    `Truncated.lower,`Truncated.attained,`Truncated.exact,`Truncated.margin,
    `Sparse.split,`Sparse.spark,`Sparse.decoder,`Cross.count_iff,`Cross.count_free,
    `Cross.count_identifies,`Cross.boundary,`Chain.not_converse]
  for name in checks ++ edges do
    let some (.thmInfo thm) := (← getEnv).find? name | throwError "missing {name}"
    let axs ← collectAxioms name
    unless axs.all (fun a => [`propext,`Quot.sound,`Classical.choice].contains a) do
      throwError "unexpected axioms for {name}: {axs}"
    IO.println s!"PASS {name}"
    if edges.contains name then
      liftTermElabM do
        let arity := thm.type.getForallArity
        let directed := name == `Chain.injectRule
        let n := if directed then arity - 1 else arity
        forallBoundedTelescope thm.type (some n) fun _ body => do
          let (l,r) ← if directed then do
              unless body.isArrow do throwError "expected an implication"
              pure (body.bindingDomain!,body.bindingBody!)
            else do
              unless body.isAppOfArity ``Iff 2 do throwError "expected an equivalence"
              pure (body.getAppArgs[0]!,body.getAppArgs[1]!)
          -- Some predicates depend on a DecidableEq instance, others do not.
          -- The final two explicit arguments must be the same A and k.
          let args := fun (e : Expr) => e.getAppArgs.toList.reverse.take 2
          unless (args l).length == 2 && args l == args r do throwError "parameters differ"
          let some a := l.getAppFn.constName? | throwError "bad source"
          let some b := r.getAppFn.constName? | throwError "bad destination"
          IO.println s!"RULE {name} {directed} {a} {b}"
