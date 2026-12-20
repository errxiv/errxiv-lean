import HardProjection
import Mathlib.Data.Fin.VecNotation
open Hard HardProjection Finset
namespace HardBoundary
noncomputable section
abbrev V := Fin 3 → ℝ
def A (x : V) := fun i => x i / 2
def y : V := ![4,1,0]
def obs : V := ![2,5/2,0]
def corr := A (obs - A y)
def update : V := fun i => y i + corr i
def chosen : Finset (Fin 3) := {0,1}
def threshold (v : V) (k : ℕ) (t : ℝ) :=
  ∃ s : Finset (Fin 3), s.card = k ∧ largest v s ∧
  (∃ i ∈ s, |v i| = t) ∧ ∀ i ∈ s, t ≤ |v i|
def published (t : ℝ) :=
  (∀ i, |y i| > t → |corr i| = 0) ∧ (∀ i, y i = 0 → |corr i| ≤ t)

theorem contraction (v w : V) :
    err (A v) 0 = err v 0 / 4 ∧
    (∑ i, v i * A w i) = ∑ i, A v i * w i := by
  constructor
  · simp [err,A,Fin.sum_univ_succ]; ring
  · apply sum_congr rfl; intro i _;unfold A;ring

theorem counter :
    sparse 2 y ∧ threshold update 2 2 ∧ published 2 ∧ ¬proj update y 2 := by
  have cy : chosen.card = 2 := by decide
  have fy : fits chosen y := by
    intro i
    fin_cases i <;> norm_num [chosen,y]
  have u : update = ![4,2,0] := by ext i;fin_cases i <;> norm_num [update,corr,A,obs,y]
  have c : corr = ![0,1,0] := by ext i;fin_cases i <;> norm_num [corr,A,obs,y]
  refine ⟨⟨chosen,cy.le,fy⟩,⟨chosen,cy,?_,⟨1,by decide,?_⟩,?_⟩,?_,?_⟩
  · intro i hi j hj
    fin_cases i <;> fin_cases j <;> norm_num [chosen,u] at *
  · norm_num [u]
  · intro i
    fin_cases i <;> norm_num [chosen,u]
  · constructor <;> intro i <;> fin_cases i <;> norm_num [y,c]
  · intro opt
    have f : fits chosen update := by
      intro i
      fin_cases i <;> norm_num [chosen,u]
    have q := opt.2 update ⟨chosen,cy.le,f⟩
    norm_num [u,y,err,Fin.sum_univ_succ] at q

theorem noChoice : ¬selected update y 2 := fun h => counter.2.2.2 (optimum _ _ _ h)

theorem missing : y 1 ≠ 0 ∧ |y 1| ≤ (2:ℝ) ∧ |update 1| = (2:ℝ) ∧ corr 1 ≠ 0 := by
  norm_num [update,corr,A,y,obs]
end
end HardBoundary
