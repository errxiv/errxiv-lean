import ShrinkMatrix
open scoped RealInnerProductSpace
namespace SpectralFit
noncomputable section
def flip := Equiv.swap (0 : Fin 2) 1
def pair (e : Fin 2 ≃ Fin 2) : BasisPair (Fin 2) (Fin 2) (Fin 2) where
  l i := EuclideanSpace.single (e i) 1
  r i := EuclideanSpace.single (e i) 1
  left := EuclideanSpace.orthonormal_single.comp e e.injective
  right := EuclideanSpace.orthonormal_single.comp e e.injective
def p := pair (Equiv.refl _)
def q := pair flip
def weights (i : Fin 2) : ℝ := i.val
def ones (_ : Fin 2) : ℝ := 1
def reduced := cut ones weights

theorem sameData : matrix p ones = matrix q ones := by
  simp [matrix,Fin.sum_univ_two,axis,p,q,pair,flip,ones,add_comm]

theorem tieExample : shape ones ∧ shape reduced ∧ Monotone weights ∧
    (∀ i, 0 ≤ weights i) ∧ best p p ones reduced weights ∧ best p q ones reduced weights ∧
    matrix p reduced ≠ matrix q reduced := by
  have a : shape ones := ⟨fun _ _ _ => le_rfl, fun _ => zero_le_one⟩
  have mw : Monotone weights := by
    intro i j h
    exact Nat.cast_le.mpr (show i.val ≤ j.val from h)
  refine ⟨a,ordered _ _ a.1 mw,mw,fun _ => Nat.cast_nonneg _,optimum _ _ _ a,?_,?_⟩
  · intro R s hs
    have h := optimum q _ weights a R s hs
    unfold loss at h ⊢
    rw [sameData]
    exact h
  · intro e
    have h := congrArg (fun A : V (Fin 2 × Fin 2) => A (0,0)) e
    norm_num [matrix,Fin.sum_univ_two,axis,outer,p,q,pair,flip,reduced,cut,ones,weights,
      EuclideanSpace.single_apply] at h
end
end SpectralFit
