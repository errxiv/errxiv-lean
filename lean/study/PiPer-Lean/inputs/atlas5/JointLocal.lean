import LocalWorlds
import GaugeCases
open Finset LocalCert DualRepair RangeCert WeakSpark Sparse
namespace JointLocal
noncomputable section
inductive Atom where
 | globalU | globalL | inject | shortest | gram | approx | localL | localU
 deriving DecidableEq
variable {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (M : (I → ℝ) →L[ℝ] F) (k : ℕ) (x : I → ℝ)

def holds : Atom → Prop
  | .globalU => rsp M k
  | .globalL => optimal M k
  | .inject => SmallP.injective M k
  | .shortest => limit M k
  | .gram => good M x
  | .approx => approximate M x
  | .localL => dual M x 1
  | .localU => strictDual M x

theorem universal : rsp M k ↔ ∀ z, (supp z).card ≤ k → strictDual M z := by
  rw [← allSigns]
  simp only [← LocalCert.fixed,SmallP.exactP,OnePoint.unique,OnePoint.mass,massCost,cost]
  rfl

theorem allLeast : optimal M k ↔ ∀ z, (supp z).card ≤ k → dual M z 1 := by
  simp only [← LocalCert.ties]
  rfl

theorem enough (bound : (supp x).card ≤ k)
    (f : rsp M k) (g : good M x) : ∀ j, holds M k x j := by
  have a := (universal M k).mp f x bound
  have w := lower M k f
  have i := positiveRange M k f
  intro j
  cases j
  · exact f
  · exact w
  · exact i
  · exact WeakSpark.strong M k i
  · exact g
  · exact necessary M x a
  · exact LocalCases.weakOfStrict M x a
  · exact a
end
end JointLocal
