import MixLine
open MeasureTheory JointSupport Finset Sparse
namespace Mixing
noncomputable section
variable {I J F : Type} [Fintype I] [Fintype J] [DecidableEq I] [AddCommGroup F] [Module ℝ F]
    (A : (I → ℝ) →ₗ[ℝ] F) (x : J → I → ℝ) (k : ℕ)
def reads (a : J → ℝ) := ∑ j, a j • A (x j)
def recovered := ∀ a : J → ℝ, (supp (mix x a)).card ≤ k ∧ A (mix x a) = reads A x a ∧
  ∀ y, (supp y).card ≤ k → A y = reads A x a → y = mix x a

theorem recover (spark : Chain.noShortKernel A.toAddMonoidHom k)
    (s : (row x).card ≤ k) : recovered A x k := by
  have h := (Chain.sparkRule A.toAddMonoidHom k).mpr spark
  intro a
  have p := (card_le_card (subset x a)).trans s
  have e : A (mix x a) = reads A x a := by simp [mix,reads,map_sum]
  exact ⟨p,e,fun y b u => h y _ b p (u.trans e.symm)⟩

omit [DecidableEq I] in
theorem restore (r : recovered A x k) : unique A k (fun j => A (x j)) ∨
    k < (row x).card := by
  classical
  rcases lt_or_ge k (row x).card with p|p
  · exact Or.inr p
  left
  refine ⟨x,⟨p,fun _ => rfl⟩,?_⟩
  intro y b
  ext j i
  let a : J → ℝ := Pi.single j 1
  have z : mix x a = x j := by simp [mix,a,Pi.single_apply,ite_smul]
  have m : reads A x a = A (x j) := z ▸ by rw [← (r a).2.1,z]
  have u : supp (y j) ⊆ row y := fun i hi => (active y i).mpr ⟨j,(Sparse.mem _ i).mp hi⟩
  have g := (r a).2.2 (y j) ((card_le_card u).trans b.1) ((b.2 j).trans m.symm)
  exact congrFun (g.trans z) i

theorem common (spark : Chain.noShortKernel A.toAddMonoidHom k) (s : (row x).card ≤ k)
    (μ ν : Measure (J → ℝ)) [ν.IsAddHaarMeasure] (h : μ ≪ ν) :
    recovered A x k ∧ (∀ᵐ a ∂μ, supp (mix x a) = row x) ∧
    unique A k (fun j => A (x j)) := by
  have r := recover A x k spark s
  exact ⟨r,preserve μ ((flat μ).mpr (continuous μ ν h)) I x,
    (restore A x k r).resolve_right (not_lt.mpr s)⟩
end
end Mixing
