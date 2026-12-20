import Faces
import Regression
import Moments
namespace SignedFace
variable {n : ℕ} {F : Type} [AddCommGroup F] [Module ℝ F]
variable (A : (Fin n → ℝ) →ₗ[ℝ] F) (S : Finset (Fin n))
theorem unitMass (x : Fin n → ℝ) :
    Recovery.mass (ReverseTV.penalty (fun _ => 1)) Finset.univ x = OnePoint.mass x := by
  simp [Recovery.mass,ReverseTV.penalty,OnePoint.mass]
theorem common : Orbit.WUnique (fun _ => 1) A.toAddMonoidHom S ↔ exactOn A S := by
  simp only [Orbit.WUnique,Recovery.Unique,unitMass,exactOn,fits,OnePoint.unique]
theorem bridge : Orbit.WNull (fun _ => 1) A.toAddMonoidHom S ↔ projected A S := by
  rw [← Orbit.weightedEdge _ (fun _ => one_pos), common,sphere]
  exact ⟨faceRule A S,fun h => back A S (pull A S h)⟩
theorem fixedTarget : exactOn A S ↔
    ∀ x, fits S x → OnePoint.epi A.toAddMonoidHom x := by
  simp only [exactOn,← OnePoint.epiRule,← OnePoint.kernel]
end SignedFace
namespace Moments
-- With only one row, the matrix cannot distinguish two equal nodes, but a single
-- nonzero coefficient is still detectable. The distinctness converse needs m ≥ 2.
theorem oneRow : full (fun _ : Bool => (0:ℝ)) 1 ∧ ¬ distinct (fun _ : Bool => (0:ℝ)) := by
  constructor
  · intro h e size
    have sum := congrFun e (0 : Fin 1)
    change ∑ i, h i * (0:ℝ) ^ (0:ℕ) = 0 at sum
    simp at sum
    funext i
    by_cases ne : h i = 0
    · exact ne
    have mem := (Sparse.mem _ i).mpr ne
    have r : (∑ j, h j) = h i := by
      apply Finset.sum_eq_single i
      · intro j _ hj
        by_contra q
        exact hj (Finset.card_le_one.mp size j ((Sparse.mem h j).mpr q) i mem)
      · simp
    have t : (∑ j, h j)=0 := by simpa using sum
    exact ne (r.symm.trans t) |>.elim
  · intro f
    have b : true = false := f rfl
    contradiction
end Moments
