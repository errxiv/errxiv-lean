import Proximal
import Isometry
import Descent
import Stability
import Uniform
import Blocks
import Lean

namespace Circuit
open Isometry Descent
variable {I : Type} [DecidableEq I] (G : I → I → ℝ) (μ : ℝ) (k : ℕ)
def Mu := coherent G μ
def Two := bound G 2 μ
def TwoS := sandwich G 2 μ
def Many := bound G k (((k:ℝ)-1)*μ)
def ManyS := sandwich G k (((k:ℝ)-1)*μ)
def Up := upper G k (1+((k:ℝ)-1)*μ)
def Spec := ∀ s : Finset I, s.card ≤ k → ∀ h, error G s h ≤ ((1+((k:ℝ)-1)*μ)-1)*e s h
def Orth := ∀ s : Finset I, s.card ≤ k → ∀ x y : I → ℝ,
  (∀ i ∈ s, x i*y i = 0) → e s x = 1 → e s y = 1 → |cross G s x y| ≤ ((k:ℝ)-1)*μ

variable (diag : ∀ i, G i i = 0) (symm : ∀ i j, G i j = G j i) (pos : 0 ≤ μ)
include diag symm pos in
theorem a : Mu G μ ↔ Two G μ := order_two G diag symm μ pos
include diag pos in
theorem b : Mu G μ → Many G μ k := fun c => coherence_bound G diag μ pos c k
omit [DecidableEq I] in
theorem c : Two G μ ↔ TwoS G μ := recovery_descent G _ _
omit [DecidableEq I] in
theorem d : Many G μ k ↔ ManyS G μ k := recovery_descent G _ _
omit [DecidableEq I] in
theorem eRule : ManyS G μ k → Up G μ k := from_sandwich G _ _
omit [DecidableEq I] in
theorem f : Up G μ k ↔ Spec G μ k := majorize G _ _
omit [DecidableEq I] in
include symm in
theorem g : Many G μ k → Orth G μ k := fun H => disjoint_unit G _ _ H symm
end Circuit

namespace Zero
open Proximal
variable (f P : ℝ → ℝ)
def MinAtZero := ∀ z, f 0 ≤ f z
def Fixed := P 0 = 0
theorem a (c : certificate f P) : MinAtZero f ↔ Fixed P := fixes f P c 0
theorem b (c : certificate f P) : MinAtZero f ↔ shrink P := scalar f P c
end Zero

namespace Recon
variable {I F : Type} {E : I → Type} [∀ i, AddCommGroup (E i)]
  [∀ i, DecidableEq (E i)] [Fintype I] [AddCommGroup F]
variable (A : ((i : I) → E i) →+ F) (k : ℕ)
def decodes := ∃ D : F → ((i : I) → E i), ∀ x, (Blocks.supp x).card ≤ k → D (A x) = x
theorem a : decodes A k ↔ Blocks.identifies A k := Blocks.decoder A k
end Recon

namespace Robust
open Uniform
variable {I F : Type} [Fintype I] [DecidableEq I] [AddCommGroup F]
variable (A : (I → ℝ) →+ F) (S : Finset I) (C : ℝ)
def minimizers := ∀ x y, A y = A x → (∀ z, A z = A x → M Finset.univ y ≤ M Finset.univ z) →
  M Finset.univ (y-x) ≤ 2*(C+1)/(C-1)*M Sᶜ x
theorem weak : stable A S C → minimizers A S C := fun H x y ha best => H x y ha (best x rfl)
end Robust

open Lean Elab Command Meta
run_cmd do
  let rules := [
    ("Gram",`Circuit.a,false),("Gram",`Circuit.b,true),("Gram",`Circuit.c,false),
    ("Gram",`Circuit.d,false),("Gram",`Circuit.eRule,true),("Gram",`Circuit.f,false),
    ("Gram",`Circuit.g,true),("Scalar",`Proximal.firm_iff,false),
    ("Scalar",`Proximal.ordered_iff,false),("Scalar",`Proximal.reflect_iff,false),
    ("Zero",`Zero.a,false),("Zero",`Zero.b,false),("Blocks",`Recon.a,false),
    ("Blocks",`Blocks.spark,false),("Stable",`Uniform.repaired,false),("Stable",`Robust.weak,true)]
  let checks := [`Stability.fiber,`Stability.exists_best,`Stability.attained,`Stability.tail,
    `Stability.all_minimizers,`Stability.fixed_reverse_fails,`Stability.sharp,`Stability.separator,
    `Uniform.forward,`Uniform.reverse,`Uniform.witness,`Blocks.split,`Blocks.decoder,
    `Proximal.separate,`Proximal.basis,`Proximal.fixes,`Proximal.of_cert,`Proximal.shrinks,
    `Proximal.scalar,`Isometry.coherence_bound,`Isometry.order_two,`Isometry.nested,
    `Isometry.monotone_constant,`Descent.expansion,`Descent.recovery_descent,`Descent.majorize,
    `Descent.upper_only,`Descent.polar,`Descent.disjoint_unit]
  for name in checks ++ rules.map (fun a => a.2.1) do
    let some (.thmInfo _) := (← getEnv).find? name | throwError "missing {name}"
    let axs ← collectAxioms name
    unless axs.all (fun a => [`propext,`Quot.sound,`Classical.choice].contains a) do
      throwError "unexpected axioms for {name}: {axs}"
    IO.println s!"CHECK {name}"
  for (group,name,one) in rules do
    let thm ← getConstInfo name
    liftTermElabM do
      let n := thm.type.getForallArity - (if one then 1 else 0)
      forallBoundedTelescope thm.type (some n) fun _ body => do
        let (l,r) ← if one then do
            unless body.isArrow do throwError "expected arrow"
            pure (body.bindingDomain!, body.bindingBody!)
          else do
            unless body.isAppOfArity ``Iff 2 do throwError "expected iff"
            pure (body.getAppArgs[0]!,body.getAppArgs[1]!)
        let some a := l.getAppFn.constName? | throwError "missing LHS"
        let some b := r.getAppFn.constName? | throwError "missing RHS"
        IO.println s!"EDGE {group} {name} {one} {a} {b}"
