import Polytope
import Mathlib.Analysis.Normed.Module.Convex
open Set Metric
open scoped Pointwise
namespace Nets
noncomputable section
variable (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H]
  [FiniteDimensional ℝ H] [Nontrivial H]

theorem both {ε : ℝ} (he : 0 < ε) (hu : ε < 1) :
    (∃ s : Finset H, (s:Set H) ⊆ closedBall 0 1 ∧ covers s (closedBall 0 1) ε ∧
        dilate s (1-ε) ∧ (s.card:ℝ) ≤ (1+2/ε)^Module.finrank ℝ H) ∧
    (∃ t : Finset H, (t:Set H) ⊆ sphere 0 1 ∧ covers t (sphere 0 1) ε ∧
        (t.card:ℝ) ≤ (1+2/ε)^Module.finrank ℝ H) := by
  obtain ⟨s,a,b,_,d⟩ := net he (closedBall (0:H) 1) Subset.rfl
  obtain ⟨t,e,f,_,g⟩ := net he (sphere (0:H) 1) sphere_subset_closedBall
  have pos := sub_pos.mpr hu
  exact ⟨⟨s,a,b,(scale _ _ pos).mp ((halfspaces _ _).mpr
    ((sampleRule _ _ pos).mpr (coverSample s b))),d⟩,⟨t,e,f,g⟩⟩

theorem large {ε : ℝ} (he : 2 < ε) (s : Finset ℝ) (hs : (s:Set ℝ) ⊆ closedBall 0 1) :
    ¬dilate s (1-ε) := by
  intro h
  obtain ⟨y,hy,e⟩ := mem_smul_set.mp (h (show (1:ℝ) ∈ closedBall 0 1 by simp))
  have a := convexHull_min hs (convex_closedBall (0:ℝ) 1) hy
  rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_le] at a
  rw [smul_eq_mul] at e
  have hne : 1-ε ≠ 0 := by linarith
  field_simp at e
  linarith [a.1]

theorem noCoverConverse : ∃ s : Finset ℝ, (s:Set ℝ) ⊆ closedBall 0 1 ∧
    contained s (1-1/2) ∧ ¬covers s (closedBall 0 1) (1/2) := by
  let s : Finset ℝ := {-1,1}
  refine ⟨s,?_,?_,?_⟩
  · simp [s,Set.insert_subset_iff]
  · intro x hx
    have i : (-1:ℝ) ∈ convexHull ℝ (s:Set ℝ) := subset_convexHull ℝ _ (by simp [s])
    have j : (1:ℝ) ∈ convexHull ℝ (s:Set ℝ) := subset_convexHull ℝ _ (by simp [s])
    rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_le] at hx
    have h := convex_convexHull ℝ (s:Set ℝ) i j (a:=(1-x)/2) (b:=(1+x)/2)
      (by linarith [hx.2]) (by linarith [hx.1]) (by ring)
    rw [smul_eq_mul,smul_eq_mul,show (1-x)/2*(-1)+(1+x)/2*1=x by ring] at h
    exact h
  · intro h
    obtain ⟨y,m,d⟩ := h 0 (by simp)
    simp [s] at m
    rcases m with rfl|rfl <;> norm_num [Real.dist_eq] at d
end
end Nets
