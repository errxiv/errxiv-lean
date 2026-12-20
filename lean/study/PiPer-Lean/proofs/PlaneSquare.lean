import PlaneLower
open Set Metric Nets
open scoped Pointwise
namespace PaperLab.Plane
noncomputable section

def pt (x y : ℝ) : ℂ := ⟨x,y⟩
def square : Finset ℂ := {pt a a,pt a (-a),pt (-a) a,pt (-a) (-a)}

theorem corner (x y : ℝ) (hx : |x|=a) (hy : |y|=a) : pt x y ∈ square := by
  rcases (le_total 0 x) with q|q <;> rcases le_total 0 y with p|p
  · rw [abs_of_nonneg q] at hx
    rw [abs_of_nonneg p] at hy
    simp [square,hx,hy]
  · rw [abs_of_nonneg q] at hx
    rw [abs_of_nonpos p] at hy
    simp [square,hx,show y = -a by linarith]
  · rw [abs_of_nonpos q] at hx
    rw [abs_of_nonneg p] at hy
    simp [square,show x = -a by linarith,hy]
  · rw [abs_of_nonpos q] at hx
    rw [abs_of_nonpos p] at hy
    simp [square,show x = -a by linarith,show y = -a by linarith]

theorem points : (square:Set ℂ) ⊆ closedBall 0 1 := by
  intro x hx
  simp only [Finset.mem_coe,square,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl <;> rw [inBall] <;> simp [pt,sqA] <;> norm_num

def side (x : ℝ) := if 0 ≤ x then a else -a

theorem sidePrice (x : ℝ) (hx : |x| ≤ 1) : (x-side x)^2 ≤ a^2 := by
  have c := abs_le.mp hx
  unfold side
  split <;> nlinarith [low]

theorem coversOne (ε : ℝ) (p : 1 < ε) : covers square (closedBall 0 1) ε := by
  intro z hz
  have bound : ‖z‖ ≤ 1 := by simpa [mem_closedBall] using hz
  have c (t : ℝ) : |side t|=a := by unfold side;split <;> simp [abs_of_pos pos]
  refine ⟨pt (side z.re) (side z.im),corner _ _ (c _) (c _),?_⟩
  apply lt_of_le_of_lt _ p
  rw [dist_eq_norm,← dist_zero_right, ← mem_closedBall,inBall]
  simp only [Complex.sub_re,Complex.sub_im,pt]
  linarith [sidePrice _ ((Complex.abs_re_le_norm z).trans bound),
    sidePrice _ ((Complex.abs_im_le_norm z).trans bound),sqA]

def inside := convexHull ℝ (square:Set ℂ)
theorem interp (x : ℝ) (hx : |x| ≤ a) (p q : ℂ) (hp : p ∈ inside) (hq : q ∈ inside) :
    ((a+x)/(2*a)) • p + ((a-x)/(2*a)) • q ∈ inside := by
  have j := abs_le.mp hx
  exact convex_convexHull ℝ (square:Set ℂ) hp hq
    (div_nonneg (by linarith) (by linarith [pos]))
    (div_nonneg (by linarith) (by linarith [pos]))
    (by rw [← add_div, show a+x+(a-x) = 2*a by ring,div_self (by linarith [pos])])

theorem lineSegment (x y : ℝ) (hx : |x| ≤ a) (hy : |y| = a) : pt x y ∈ inside := by
  have j (u : ℝ) (hu : |u|=a) : pt u y ∈ inside :=
    subset_convexHull ℝ (square:Set ℂ) (corner u y hu hy)
  have v := interp x hx _ _ (j a (abs_of_pos pos)) (j (-a) (by simp [abs_of_pos pos]))
  have ne := pos.ne'
  convert v using 1
  apply Complex.ext <;> simp only [pt,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul] <;> field_simp <;> ring

theorem contains {r : ℝ} (le : r ≤ a) : contained square r := by
  intro z hz
  rw [mem_closedBall,dist_zero_right] at hz
  have j := (Complex.abs_re_le_norm z).trans (hz.trans le)
  have k := (Complex.abs_im_le_norm z).trans (hz.trans le)
  have v := interp z.im k _ _ (lineSegment z.re a j (abs_of_pos pos))
    (lineSegment z.re (-a) j (by simp [abs_of_pos pos]))
  have ne := pos.ne'
  change z ∈ inside
  convert v using 1
  apply Complex.ext <;> simp only [pt,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul] <;> field_simp <;> ring

theorem budgetOk {ε : ℝ} (p : 1 < ε) (t : ε ≤ 1+a) :
    (square.card:ℝ) ≤ (1+2/ε)^Module.finrank ℝ ℂ := by
  have step (x : ℂ) (s : Finset ℂ) : (insert x s).card ≤ s.card + 1 :=
    Finset.card_insert_le _ _
  have u : square.card ≤ 4 := by
    unfold square
    apply (step _ _).trans
    apply Nat.succ_le_succ
    apply (step _ _).trans
    apply Nat.succ_le_succ
    apply (step _ _).trans
    simp
  have v : 1 ≤ 2/ε := (le_div_iff₀ (by linarith)).mpr (by linarith [high])
  rw [dimension]
  have w : (square.card:ℝ) ≤ 4 := by exact_mod_cast u
  nlinarith

theorem exactPlane (ε : ℝ) (p : 0 < ε) :
    statement ε ↔ ε ≠ 1 ∧ ε ≤ 1+Real.sqrt (1/2) := by
  change statement ε ↔ ε ≠ 1 ∧ ε ≤ 1+a
  constructor
  · exact fun h => ⟨fun e => zeroDenom (e ▸ h),le_of_not_gt fun t => upper t h⟩
  rintro ⟨n,l⟩
  rcases lt_or_gt_of_ne n with lt|gt
  · exact small ε p lt
  exact ⟨square,points,coversOne ε gt,(reverseScale square gt).mpr (contains (by linarith)),budgetOk gt l⟩

end
end PaperLab.Plane
