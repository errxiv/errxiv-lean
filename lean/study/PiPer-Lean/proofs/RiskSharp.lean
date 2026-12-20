import Project
open Finset LocalCert DualRepair RangeCert WeakSpark Sparse Orders Noisy FibreTest Fused
open scoped RealInnerProductSpace
namespace PaperLab
noncomputable section
open CompleteEight

namespace Threshold
abbrev X := Fin 3 → ℝ
def x : X := ![1,1,0]
def v (t : ℝ) : X := ![t, 1-t, 1]
def M (t : ℝ) := Project.instrument (v t) 2 1
theorem size : supp x = {0,1} := by ext i;fin_cases i <;> simp [x,supp]

variable (L : ℝ)
theorem coefficient (pos : 0 ≤ L) (lb : 1 ≤ 2 * L^2) :
    ∃ t : ℝ, norm2 (supp x) (v t) = L := by
  let r := Real.sqrt (2 * L^2 - 1)
  have a : r^2 = 2 * L^2 - 1 := Real.sq_sqrt (by linarith)
  refine ⟨(1+r)/2,?_⟩
  apply (sq_eq_sq₀ (Noisy.nonneg _ _) pos).mp
  rw [Noisy.square,size]
  norm_num [E,v]
  linarith

theorem edge (pos : 0 ≤ L) (lb : 1 ≤ 2 * L^2) :
    ∃ t : ℝ, (∀ C, risk (M t) x C ↔ L ≤ C) ∧
       dual (M t) x 1 ∧ ¬ strictDual (M t) x ∧
       ∀ e q : ℝ, 0 ≤ e → 0 ≤ q → (near (M t) x e q ↔ 1 ≤ q + L * e) := by
  obtain ⟨t,a⟩ := coefficient L pos lb
  have l : line (M t) (v t) := Project.kernel _ 2 1 (by rfl) one_ne_zero
  have h : |slope x (v t)| = 1 := by
    norm_num [slope,x,v,sign,Fin.sum_univ_succ]
  have b : outside x (v t) = 1 := by norm_num [outside,x,v,Fin.sum_univ_succ]
  refine ⟨t,fun C => ?_,?_,?_,fun e q he hq => ?_⟩
  · simp [l.control x,h,b,a]
  · simp [l.localWeak x,h,b]
  · simp [l.localStrict x,h,b]
  · rw [l.fit x he hq,h,b,a,one_mul,add_comm]

def uniform (e q : ℝ) := ∀ (I F : Type) [Fintype I] [DecidableEq I]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (N : (I → ℝ) →L[ℝ] F) (y : I → ℝ),
    risk N y L → near N y e q → strictDual N y

theorem sharp (pos : 0 ≤ L) (lb : 1 ≤ 2 * L^2) (e q : ℝ) (he : 0 ≤ e) (hq : 0 ≤ q) :
    uniform L e q ↔ q + L * e < 1 := by
  refine ⟨fun all => ?_,fun g _ _ _ _ _ _ N y r n => guarantee N y n he hq r g⟩
  by_contra! h
  obtain ⟨t,c,_,notUnique,fit⟩ := edge L pos lb
  exact notUnique (all _ _ (M t) x ((c L).mpr le_rfl) ((fit e q he hq).mpr h))

end Threshold
end
end PaperLab
