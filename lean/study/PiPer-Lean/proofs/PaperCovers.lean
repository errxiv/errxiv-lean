import NetClauses
open Set Metric Nets
open scoped Pointwise
namespace PaperLab.Plane
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Literal union of translates of the scaled closed ball. -/
def unionCover (s : Finset H) (X : Set H) (ε : ℝ) :=
    ∀ z ∈ X, ∃ y ∈ s, ∃ t ∈ closedBall (0:H) 1, z = y + ε • t

theorem unionIff (s : Finset H) (X : Set H) (ε : ℝ) (he : 0 < ε) :
    unionCover s X ε ↔ ∀ z ∈ X, ∃ y ∈ s, dist z y ≤ ε := by
  constructor
  · intro h z hz
    obtain ⟨y,hy,t,m,rfl⟩ := h z hz
    refine ⟨y,hy,?_⟩
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos he]
    exact mul_le_of_le_one_right he.le (by simpa [mem_closedBall] using m)
  · intro h z hz
    obtain ⟨y,hy,m⟩ := h z hz
    refine ⟨y,hy,ε⁻¹ • (z-y),?_,?_⟩
    · rw [dist_eq_norm] at m
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he)]
      exact (inv_mul_le_iff₀ he).mpr (by simpa)
    · rw [smul_inv_smul₀ he.ne',add_sub_cancel]

theorem relax (s : Finset H) (X : Set H) (ε : ℝ) (he : 0 < ε) (f : covers s X ε) :
    unionCover s X ε := by
  rw [unionIff s X ε he]
  intro z hz
  obtain ⟨y,hy,t⟩ := f z hz
  exact ⟨y,hy,t.le⟩

def paperBall (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (ε : ℝ) :=
    ∃ s : Finset X, (s:Set X) ⊆ closedBall 0 1 ∧ unionCover s (closedBall 0 1) ε ∧
      dilate s (1-ε) ∧ (s.card:ℝ) ≤ (1+2/ε)^Module.finrank ℝ X

theorem literalPlane {ε : ℝ} (he : 0 < ε) :
    paperBall ℂ ε ↔ ε ≠ 1 ∧ ε ≤ 1+Real.sqrt (1/2) := by
  constructor
  · rintro ⟨s,i,_,d,n⟩
    constructor
    · intro v
      subst ε
      obtain ⟨z,_,e⟩ := mem_smul_set.mp (d (show (1:ℂ) ∈ closedBall 0 1 by simp))
      simp at e
    · by_contra! k
      change 1+a < ε at k
      have five := four (show a < ε-1 by linarith)
        ((reverseScale s (show 1 < ε by linarith [pos])).mp d) i
      rw [dimension] at n
      exact (not_lt.mpr (show (5:ℝ) ≤ s.card by exact_mod_cast five)) (n.trans_lt (budget k))
  · intro h
    obtain ⟨s,i,t,d,n⟩ := (exactPlane ε he).mpr h
    exact ⟨s,i,relax _ _ ε he t,d,n⟩

theorem literalLine {ε : ℝ} (he : 0 < ε) : paperBall ℝ ε ↔ ε ≠ 1 ∧ ε ≤ 2 := by
  constructor
  · rintro ⟨s,i,_,d,_⟩
    refine ⟨fun h => ?_,le_of_not_gt fun k => Nets.large k s i d⟩
    subst ε
    obtain ⟨z,_,e⟩ := mem_smul_set.mp (d (show (1:ℝ) ∈ closedBall 0 1 by simp))
    simp at e
  · intro h
    obtain ⟨s,i,t,d,n⟩ := (exactLine ε he).mpr h
    exact ⟨s,i,relax _ _ ε he t,d,n⟩

theorem literalSphere [FiniteDimensional ℝ H] [Nontrivial H] {ε : ℝ} (p : 0 < ε) :
    ∃ t : Finset H, (t:Set H) ⊆ sphere 0 1 ∧ unionCover t (sphere 0 1) ε ∧
      (t.card:ℝ) ≤ (1+2/ε)^Module.finrank ℝ H := by
  obtain ⟨t,a₀,b,c⟩ := sphereOK H p
  exact ⟨t,a₀,relax _ _ _ p b,c⟩

end
end PaperLab.Plane
