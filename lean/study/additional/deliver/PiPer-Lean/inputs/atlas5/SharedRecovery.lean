import GaugeCases
import Exponent
import Extend
open Finset Sparse RangeCert
namespace SharedRecovery
noncomputable section
variable {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (A : (Fin n → ℝ) →L[ℝ] F) (k : ℕ)
def embed : Atlas.Model n F where
  A := A.toLinearMap.toAddMonoidHom
  G _ _ := 0
  k := k
  C := 2
  μ := 0
  positive := by norm_num
  nonneg := le_rfl
  diag _ := rfl
  symm _ _ := rfl

theorem ident (p : Atlas.Model n F) (a : p.A = A.toLinearMap.toAddMonoidHom) (e : p.k = k) :
    Atlas.injective p ↔ SmallP.injective A k := by
  rw [Atlas.injective,a,e];rfl

theorem norm (p : Atlas.Model n F) (a : p.A = A.toLinearMap.toAddMonoidHom) (e : p.k = k) :
    Atlas.exactL1 p ↔ SmallP.exactP A k 1 := by
  unfold Atlas.exactL1 Atlas.allS
  simp only [a,e,SignedFace.common,SmallP.exactP,SmallP.mass,Real.rpow_one]
  constructor
  · intro h x b
    have f : SignedFace.fits (supp x) x := by
      intro i hi
      by_contra nz
      exact hi ((Sparse.mem x i).mpr nz)
    exact h _ b x f
  intro h s b x f
  have z : supp x ⊆ s := by
    intro i hi
    by_contra ne
    exact (Sparse.mem _ _).mp hi (f i ne)
  exact h x ((card_le_card z).trans b)

theorem sign (p : Atlas.Model n F) (a : p.A = A.toLinearMap.toAddMonoidHom) (e : p.k = k) :
    Atlas.exactL1 p ↔ rsp A k := (norm A k p a e).trans (allSigns A k)

theorem lowerPowers : rsp A k ↔ Capacity.allLower A k 1 :=
  (allSigns A k).symm.trans ((SmallP.normRule A k one_pos).trans
    (Capacity.allRule A k 1 one_pos le_rfl))

theorem weakAtOne : GaugeLaw.allCost A k 1 ↔ GaugeLaw.allOptimal A k :=
  (GaugeLaw.rule A k 1 zero_le_one).symm.trans ((weak A k).trans (GaugeLaw.ties A k))

theorem noLoss : Atlas.exactL1 (embed A k) ↔ GaugeLaw.allUnique A k :=
  (sign A k _ rfl rfl).trans ⟨fun h => GaugeLaw.force A k (GaugeLaw.budget A k h),
    GaugeLaw.extract A k⟩
end
end SharedRecovery
