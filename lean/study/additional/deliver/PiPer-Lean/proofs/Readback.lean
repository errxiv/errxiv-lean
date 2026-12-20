import MedianBreak
import Diagonal
import HardProjection
import HalfComplex
import ReflectionGap
import OneColumn
import JointRequired

namespace PaperLab.Readback
noncomputable section

/-- Fact 2.12. Starting from uniqueness of the constrained optimization
    problem needs the first equivalence in addition to the two in the index. -/
theorem source2149 {E : Type} [AddCommGroup E] [Module ℝ E] (d : Demix.Problem E) :
    Demix.success d ↔ Demix.trivial d :=
  (Demix.first d).trans ((Demix.disjoint d).trans (Demix.intersection d))

/-- A different objective with the other function constrained. Its truth
    does not license interchanging objective and constraint in the wording. -/
theorem transpose2149 {E : Type} [AddCommGroup E] [Module ℝ E] (d : Demix.Problem E) :
    Demix.reversed d ↔ Demix.trivial d :=
  (Demix.second d).trans ((Demix.disjoint d).trans (Demix.intersection d))

/-- V03, zero edge cost. Uniform nonnegative threshold, real coordinates. -/
theorem soft03 {I : Type} [Fintype I] (a : ℝ) (p : 0 ≤ a) (y z : I → ℝ) :
    Fused.optimal (Fused.diagonal fun _ => a) y z ↔
      z = fun i => Fused.sign (y i) * max (|y i|-a) 0 := by
  rw [Fused.unique (fun _ : I => a) (fun _ => p) y z]
  have eq : Fused.shrink (fun _ : I => a) y = fun i => Fused.sign (y i) * max (|y i| - a) 0 :=
    funext fun i => Fused.formula p (y i)
  rw [eq]

/-- V05, real ties. Existence of a best support cannot be read as uniqueness. -/
theorem two05 :
    let x : Fin 2 → ℝ := ![1,1]
    let p := Hard.cut {0} x
    let q := Hard.cut {1} x
    HardProjection.proj x p 1 ∧ HardProjection.proj x q 1 ∧ p ≠ q := by
  intro x p q
  have l (i : Fin 2) : HardProjection.proj x (Hard.cut {i} x) 1 := by
    refine HardProjection.optimum x _ 1 ⟨{i},by simp,?_,rfl⟩
    intro j _ k _
    fin_cases j <;> fin_cases k <;> norm_num [x]
  refine ⟨l 0,l 1,fun e => ?_⟩
  have h := congrFun e 0
  norm_num [p,q,Hard.cut,x] at h

/-- HalfPaper.unique is about the threshold scalar. Multiple optimal
    complex points may produce precisely this input. -/
theorem two04 : (∃! t, HalfPaper.threshold 1 2 t) ∧
    HalfPaper.threshold 1 2 (3/2) ∧
    (∀ x, HalfComplex.costC 0 ≤ HalfComplex.costC x) ∧
    (∀ x, HalfComplex.costC 1 ≤ HalfComplex.costC x) ∧
    ¬∃ H : ℂ → ℂ, ∀ x, (∀ t, HalfComplex.costC x ≤ HalfComplex.costC t) →
       x = H (HalfComplex.input x) := by
  have a : HalfPaper.threshold 1 2 (3/2) := by norm_num [HalfPaper.threshold]
  obtain ⟨m,n,_,_,z⟩ := HalfComplex.collision
  exact ⟨⟨3/2,a,fun t h => HalfPaper.unique 1 2 _ _ h a⟩,a,m,n,z⟩

theorem direction1927 :
    RealSpace.Firm ReflectionGap.half ∧
    ¬(∀ x y : ℝ, ‖x-y‖ ≤ ‖(2 * ReflectionGap.half x-x)-(2 * ReflectionGap.half y-y)‖) ∧
    ¬ RealSpace.Firm (fun x : ℝ => 2*x) ∧
    (∀ x y : ℝ, ‖x-y‖ ≤ ‖(2*(2*x)-x)-(2*(2*y)-y)‖) :=
  ⟨ReflectionGap.firm,ReflectionGap.shrinks,ReflectionGap.reverse⟩

theorem separate4584 :
    MedianBound.all 1 1 (MedianBound.rate 3) ∧
      ¬MedianBound.nullBound 1 1 3 ∧
      ¬(MedianBound.all 1 1 (MedianBound.rate 3) → MedianBound.nullBound 1 1 3) := by
  obtain ⟨_,_,ok,no,_⟩ := MedianBound.witness
  exact ⟨ok,no,fun h => no (h ok)⟩

theorem orderOne :
    Orders.RIP Orders.copies 1 (1/10) ∧ (1/10:ℝ) < (2-1/2)/(2+2*(1/2)*(5/1)) ∧
    (1/10:ℝ) < 3/(4+2*(5/1)) ∧ ¬ Orders.certificate Orders.copies 1 5 (1/2) :=
  Orders.failureOne.2.2.2

end
end PaperLab.Readback
