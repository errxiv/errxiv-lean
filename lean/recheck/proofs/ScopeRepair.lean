import Hilbert
import DualRepair
import MedianForward
import GramFrontier
open scoped RealInnerProductSpace
namespace Recheck

-- T2929 and the nonexpansive correction of T1927, on the actual domain.
theorem reflectOn {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D : Set H) (T : D → H) :
    (∀ x y : D, ‖T x-T y‖^2 ≤ ⟪T x-T y, (x:H)-(y:H)⟫) ↔
    (∀ x y : D, ‖((2:ℝ) • T x - (x:H)) - ((2:ℝ) • T y - (y:H))‖ ≤ ‖(x:H)-(y:H)‖) := by
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),sub_sub_sub_comm,← smul_sub,
    norm_sub_sq_real ((2:ℝ) • (T x-T y)) ((x:H)-(y:H)),real_inner_smul_left,
    norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  constructor <;> intro h <;> linarith

-- T5668 and T2281: a strict improvement over two tied minimizers suffices.
-- The codomain can include +∞. Existence of such an improvement must be checked
-- on the effective domain before applying this lemma.
theorem strictTie {X R : Type} [LinearOrder R] (f : X → R) (D : Set X)
    (better : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → f x = f y → ∃ z ∈ D, f z < f x) :
    Set.Subsingleton {x | x ∈ D ∧ ∀ y ∈ D, f x ≤ f y} := by
  intro x hx y hy
  by_contra h
  obtain ⟨z,dz,lt⟩ := better x hx.1 y hy.1 h (le_antisymm (hx.2 y hy.1) (hy.2 x hx.1))
  exact (not_lt_of_ge (hx.2 z dz)) lt

-- T5439: retain the exact two quarter bounds and end at uniqueness.
open DualRepair LocalCert PaperLab.Threshold
theorem certificate {I F : Type} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A : (I → ℝ) →L[ℝ] F) (x : I → ℝ)
    (g : good A x) (c : near A x (1/4) (1/4)) :
    OnePoint.unique A.toLinearMap.toAddMonoidHom x := by
  have q := (gramSharp (1/4) (1/4) (by norm_num) (by norm_num)).mpr (by norm_num)
  exact (LocalCert.fixed A x).mpr (q I F A x g c)

end Recheck
#print axioms Recheck.reflectOn
#print axioms Recheck.strictTie
#print axioms Recheck.certificate
#check RealSpace.reflect
#check DualRepair.paper
#check MedianBound.common
