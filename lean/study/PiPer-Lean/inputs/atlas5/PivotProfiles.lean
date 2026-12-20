import PivotCases
open MetricCases Pivot Finset
namespace PivotCases
noncomputable section
def axes (b : ℝ) : Sample := ![pair b 0,pair 0 1]
def T : Set Sample := {v | ∃ b : ℝ, 1 ≤ b ∧ v = axes b}

theorem axesOk : stable univ T := by
  refine ⟨1,one_pos,?_⟩
  rintro _ ⟨b,h,rfl⟩ a
  rw [MetricCases.sq]
  simp [sumV,axes,pair,Fin.sum_univ_two,mul_pow]
  nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ b^2 by nlinarith) (sq_nonneg (a 0))]

theorem axesBig : ¬cap univ T := by
  rintro ⟨K,p,h⟩
  have w := h (axes (K+1)) ⟨_,by linarith,rfl⟩ 0 (mem_univ _)
  simp [MetricCases.sq,axes,pair] at w
  nlinarith [sq_nonneg K]

theorem noPivot (D : Set Sample) (z : 0 ∈ D) : ¬pivots univ D := by
  rintro ⟨K,_,h⟩
  have v := h 0 z 0 (mem_univ _) 0
  norm_num [sumV] at v

theorem smaller {D U : Set Sample} (h : D ⊆ U) (k : cap univ U) : cap univ D := by
  obtain ⟨K,p,b⟩ := k
  exact ⟨K,p,fun _ v => b _ (h v)⟩

theorem entails {D : Set Sample} (h : stable univ D) : pivots univ D :=
  before _ _ (erase _ _ (one _ _ h))

def realizes (u p g : Bool) := ∃ D : Set Sample,
    (cap univ D ↔ u) ∧ (pivots univ D ↔ p) ∧ (stable univ D ↔ g)
theorem exactly (u p g : Bool) : realizes u p g ↔ ((g → p) ∧ (u ∧ p → g)) := by
  constructor
  · rintro ⟨D,a,b,c⟩
    rw [← a,← b,← c]
    exact ⟨entails,fun h => combine _ _ h.1 h.2⟩
  · intro h
    have z := noPivot {0} rfl
    have n : ¬stable univ ({0} : Set Sample) := fun t => z (entails t)
    have o := noPivot Set.univ (Set.mem_univ 0)
    have r : ¬stable univ (Set.univ : Set Sample) := fun t => o (entails t)
    have b : ¬cap univ (Set.univ : Set Sample) := fun w => axesBig (smaller (Set.subset_univ _) w)
    have c : cap univ ({0} : Set Sample) := ⟨0,le_rfl,by simp⟩
    have ip : pivots univ ({axes 1} : Set Sample) := by
      apply entails
      obtain ⟨K,hK,q⟩ := axesOk
      refine ⟨K,hK,?_⟩
      rintro v (e : v = axes 1)
      exact q v ⟨1,le_rfl,e⟩
    have k : cap univ ({axes 1} : Set Sample) := by
      refine ⟨1,zero_le_one,?_⟩
      rintro v (e : v = axes 1) i _
      rw [e,MetricCases.sq]
      fin_cases i <;> norm_num [axes,pair]
    cases u <;> cases p <;> cases g <;> simp [realizes] at *
    · exact ⟨Set.univ,b,o,r⟩
    · exact ⟨S,missing,uniform,fails⟩
    · exact ⟨T,axesBig,entails axesOk,axesOk⟩
    · exact ⟨{0},c,z,n⟩
    · exact ⟨{axes 1},k,ip,combine _ _ k ip⟩
end
end PivotCases
