import PlaneSquare
open Set Metric Nets
open scoped Pointwise
namespace PaperLab.Plane
noncomputable section

def spherePart (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] (ε : ℝ) :=
  ∃ t : Finset H, (t:Set H) ⊆ sphere 0 1 ∧ covers t (sphere 0 1) ε ∧
    (t.card:ℝ) ≤ (1+2/ε)^Module.finrank ℝ H

theorem sphereOK (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] [Nontrivial H] {ε : ℝ} (p : 0 < ε) : spherePart H ε := by
  obtain ⟨t,e,f,_,g⟩ := Nets.net p (sphere (0:H) 1) sphere_subset_closedBall
  exact ⟨t,e,f,g⟩

theorem bothPlane (ε : ℝ) (p : 0 < ε) :
    statement ε ∧ spherePart ℂ ε ↔ ε ≠ 1 ∧ ε ≤ 1+Real.sqrt (1/2) := by
  rw [and_iff_left (sphereOK ℂ p)]
  exact exactPlane ε p

def interval (ε : ℝ) := ∃ s : Finset ℝ,
    (s:Set ℝ) ⊆ closedBall 0 1 ∧ covers s (closedBall 0 1) ε ∧
    dilate s (1-ε) ∧ (s.card:ℝ) ≤ (1+2/ε)^Module.finrank ℝ ℝ

theorem endpoints (ε : ℝ) (p : 1 < ε) (le : ε ≤ 2) : interval ε := by
  let s : Finset ℝ := {-1,1}
  refine ⟨s,?_,?_,?_,?_⟩
  · simp [s,Set.insert_subset_iff]
  · intro x h
    rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_le] at h
    rcases le_total 0 x with l|l
    · refine ⟨1,by simp [s],?_⟩
      rw [Real.dist_eq,abs_lt]
      constructor <;> linarith
    · refine ⟨-1,by simp [s],?_⟩
      rw [Real.dist_eq,abs_lt]
      constructor <;> linarith
  · intro x h
    let z := (1-ε)*x
    have q : |z| ≤ 1 := by
      rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs] at h
      unfold z
      rw [abs_mul]
      exact mul_le_one₀ (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_nonneg _) h
    have l := abs_le.mp q
    have i : (-1:ℝ) ∈ convexHull ℝ (s:Set ℝ) := subset_convexHull ℝ _ (by simp [s])
    have j : (1:ℝ) ∈ convexHull ℝ (s:Set ℝ) := subset_convexHull ℝ _ (by simp [s])
    have u := convex_convexHull ℝ (s:Set ℝ) i j (a:=(1-z)/2) (b:=(1+z)/2)
      (by linarith) (by linarith) (by ring)
    rw [smul_eq_mul,smul_eq_mul,show (1-z)/2*(-1)+(1+z)/2*1=z by ring] at u
    exact mem_smul_set.mpr ⟨z,u,by rw [smul_eq_mul];exact inv_mul_cancel_left₀ (by linarith) x⟩
  · have h : 1 ≤ 2/ε := (le_div_iff₀ (by linarith)).mpr (by linarith)
    have cs : s.card = 2 := by norm_num [s]
    rw [cs,Module.finrank_self,pow_one]
    norm_num
    linarith

theorem exactLine (ε : ℝ) (p : 0 < ε) : interval ε ↔ ε ≠ 1 ∧ ε ≤ 2 := by
  constructor
  · rintro ⟨s,a₀,_,h,_⟩
    refine ⟨fun v => ?_,le_of_not_gt fun t => Nets.large t s a₀ h⟩
    subst ε
    obtain ⟨z,_,e⟩ := mem_smul_set.mp (h (show (1:ℝ) ∈ closedBall 0 1 by simp))
    simp at e
  rintro ⟨n,q⟩
  rcases lt_or_gt_of_ne n with lt|gt
  · exact (Nets.both ℝ p lt).1
  exact endpoints ε gt q

theorem separates : interval (7/4) ∧ spherePart ℂ (7/4) ∧ ¬ statement (7/4) := by
  refine ⟨endpoints _ (by norm_num) (by norm_num), sphereOK _ (by norm_num),upper ?_⟩
  nlinarith [sqA]

end
end PaperLab.Plane
