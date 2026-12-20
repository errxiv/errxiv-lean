import Packing
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
open Set Metric
open scoped Pointwise
namespace Nets
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] (s : Finset H) (r : ℝ)

def contained := closedBall (0:H) r ⊆ convexHull ℝ (s:Set H)
def dilate := closedBall (0:H) 1 ⊆ r⁻¹ • convexHull ℝ (s:Set H)
def sample := ∀ f : H →L[ℝ] ℝ, ∃ y ∈ s, r*‖f‖ ≤ f y
def faces := ∀ f : H →L[ℝ] ℝ, ∀ c : ℝ, (∀ y ∈ s, f y ≤ c) →
    ∀ x ∈ closedBall (0:H) r, f x ≤ c
def dual := ∀ f : H →L[ℝ] ℝ, (∀ y ∈ s, f y ≤ 1) → r*‖f‖ ≤ 1

theorem scale (hr : 0 < r) : contained s r ↔ dilate s r := by
  constructor
  · intro h x hx
    refine mem_smul_set.mpr ⟨r • x,h ?_,inv_smul_smul₀ hr.ne' x⟩
    simp only [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr] at *
    exact mul_le_of_le_one_right hr.le hx
  · intro h x hx
    have u : r⁻¹ • x ∈ closedBall (0:H) 1 := by
      simp only [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos
        (inv_pos.mpr hr),inv_mul_le_iff₀ hr,mul_one] at *
      exact hx
    obtain ⟨y,hy,e⟩ := mem_smul_set.mp (h u)
    have : y=x := by simpa only [smul_inv_smul₀ hr.ne'] using congrArg (fun z : H => r • z) e
    exact this ▸ hy

theorem halfspaces : contained s r ↔ faces s r := by
  constructor
  · intro h f c hc x hx
    have k : (s:Set H) ⊆ {z | f z ≤ c} := fun z hz => hc z hz
    exact convexHull_min k (convex_halfSpace_le f.toLinearMap.isLinear c) (h hx)
  · intro h x hx
    by_contra hn
    obtain ⟨f,c,u,v⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
        s.finite_toSet.isCompact_convexHull.isClosed hn
    exact (not_le.mpr v) (h f c (fun y hy => (u y (subset_convexHull ℝ _ hy)).le) x hx)

theorem dominates (f : H →L[ℝ] ℝ) (x : H) : f x ≤ ‖f‖*‖x‖ :=
  (le_abs_self _).trans (by rw [← Real.norm_eq_abs];exact f.le_opNorm x)

theorem sampleRule (hr : 0 < r) : faces s r ↔ sample s r := by
  constructor
  · intro h f
    have ne : s.Nonempty := by
      by_contra hn
      have u := h 0 (-1) (fun y hy => (hn ⟨y,hy⟩).elim) 0 (by simp [hr.le])
      norm_num at u
    obtain ⟨y,hy,m⟩ := s.exists_max_image f ne
    have bd := h f (f y) m
    have nz : 0 ≤ f y := by simpa using bd 0 (by simp [hr.le])
    refine ⟨y,hy,?_⟩
    rw [mul_comm,← le_div_iff₀ hr]
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg nz hr.le)
    intro x hx
    have e := bd (r • x) (by simp [norm_smul,hx,abs_of_pos hr])
    have a := bd (r • -x) (by simp [norm_smul,hx,abs_of_pos hr])
    simp only [map_smul,map_neg,smul_eq_mul] at e a
    rw [Real.norm_eq_abs,le_div_iff₀ hr,mul_comm,← abs_of_pos hr,← abs_mul,abs_le]
    constructor <;> linarith
  · intro h f c hc x hx
    obtain ⟨y,hy,b⟩ := h f
    simp only [mem_closedBall,dist_zero_right] at hx
    exact (dominates f x).trans ((mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans
      (by rw [mul_comm];exact b.trans (hc y hy)))

theorem polar (hr : 0 < r) (hne : s.Nonempty) : sample s r ↔ dual s r := by
  constructor
  · intro h f hf
    obtain ⟨y,hy,d⟩ := h f
    exact d.trans (hf _ hy)
  · intro h f
    obtain ⟨y,hy,m⟩ := s.exists_max_image f hne
    refine ⟨y,hy,?_⟩
    by_contra! gap
    have n : f ≠ 0 := by intro e;rw [e] at gap;simp at gap
    have e := mul_pos hr (norm_pos_iff.mpr n)
    obtain ⟨c,c1,c2⟩ := exists_between (max_lt gap e)
    have cp : 0 < c := (le_max_right _ _).trans_lt c1
    have z := h (c⁻¹ • f) (by
      intro a ha
      rw [ContinuousLinearMap.smul_apply,smul_eq_mul,inv_mul_le_iff₀ cp,mul_one]
      exact (m a ha).trans ((le_max_left _ _).trans c1.le))
    have g : ‖f‖ ≤ c * ‖c⁻¹ • f‖ := by
      apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
      intro x hx
      have u := (c⁻¹ • f).le_opNorm x
      rw [ContinuousLinearMap.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr cp),
        hx,mul_one,inv_mul_le_iff₀ cp] at u
      exact u
    exact (not_le.mpr c2) ((mul_le_mul_of_nonneg_left g hr.le).trans (by linarith [mul_le_mul_of_nonneg_left z cp.le]))
theorem coverSample {ε : ℝ} (h : covers s (closedBall 0 1) ε) : sample s (1-ε) := by
  intro f
  obtain ⟨a,ha,_⟩ := h 0 (by simp)
  obtain ⟨y,hy,m⟩ := s.exists_max_image f ⟨a,ha⟩
  have bd (x : H) (hx : ‖x‖ ≤ 1) : f x ≤ f y + ‖f‖*ε := by
    obtain ⟨z,hz,d⟩ := h x (by simpa)
    rw [dist_eq_norm] at d
    have v := (dominates f (x-z)).trans (mul_le_mul_of_nonneg_left d.le (norm_nonneg _))
    rw [map_sub] at v
    linarith [m z hz]
  have pos : 0 ≤ f y + ‖f‖*ε := by simpa using bd 0 (by simp)
  have t : ‖f‖ ≤ f y + ‖f‖*ε := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm pos
    intro x hx
    rw [Real.norm_eq_abs,abs_le]
    have a' := bd (-x) (by simp [hx])
    rw [map_neg] at a'
    exact ⟨by linarith,bd x hx.le⟩
  exact ⟨y,hy,by linarith⟩
end
end Nets
