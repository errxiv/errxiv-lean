import PivotLink
import MetricCases
open MetricCases Pivot Finset
open scoped RealInnerProductSpace
namespace PivotCases
noncomputable section
abbrev Idx := Fin 2
abbrev Sample := Idx → V 2
def shear (m : ℝ) : Sample := ![pair 2 0, pair (2*m) 2]
def S := Set.range shear

theorem lower (m : ℝ) : residual univ (shear m) (1/4) := by
  intro i _ r
  fin_cases i
  · have e : earlier univ (0:Idx) = ∅ := by decide
    erw [e,MetricCases.sq]; norm_num [sumV,shear,pair]
  · have e : earlier univ (1:Idx) = {0} := by decide
    erw [e,MetricCases.sq]
    norm_num [sumV,shear,pair]
    nlinarith [sq_nonneg (2*m+r 0*2)]

theorem uniform : pivots univ S :=
  ⟨1/4,by norm_num,by rintro _ ⟨m,rfl⟩;exact lower m⟩

theorem fails : ¬stable univ S := by
  rintro ⟨D,p,t⟩
  let m := 4*D+1
  have v := t _ (show shear m ∈ S from ⟨m,rfl⟩) ![-m,1]
  rw [sq] at v
  simp [sumV,Fin.sum_univ_two,shear,pair] at v
  unfold m at v
  nlinarith [sq_nonneg D]

theorem missing : ¬cap univ S :=
  fun h => fails (combine _ _ h uniform)

def gram (v : Sample) (a : Idx → ℝ) (j : Idx) := ∑ i, a i * ⟪v j, v i⟫
def eig (v : Sample) (l : ℝ) := ∃ a : Idx → ℝ, a ≠ 0 ∧ ∀ j, gram v a j = l * a j
theorem explicit (t : ℝ) (p : 0 < t) :
    eig (shear (t⁻¹-t)) (4*t^2) := by
  refine ⟨![1,-t],fun h => ?_,?_⟩
  · have e := congrFun h 0
    norm_num at e
  · intro i
    fin_cases i <;> simp [gram,shear,pair,PiLp.inner_apply,Fin.sum_univ_two]
    all_goals (field_simp;ring)

theorem cannotBound (c : ℝ) (p : 0 < c) :
    ∃ v : Sample, residual univ v (1/4) ∧ ∃ l : ℝ, 0 < l ∧ l < c ∧ eig v l := by
  let t := Real.sqrt c / 4
  have q : 0 < t := by unfold t;positivity
  refine ⟨_,lower (t⁻¹-t),_,by positivity,?_,explicit t q⟩
  unfold t
  nlinarith [Real.sq_sqrt p.le]
end
end PivotCases
