import NetBoth
import Mathlib.Analysis.Complex.Basic
open Set Metric Nets
open scoped Pointwise
namespace PaperLab.Plane
noncomputable section
/-- The two-dimensional real Euclidean plane. -/
def statement (ε : ℝ) := ∃ s : Finset ℂ,
    (s:Set ℂ) ⊆ closedBall 0 1 ∧ covers s (closedBall 0 1) ε ∧
    dilate s (1-ε) ∧ (s.card:ℝ) ≤ (1+2/ε)^Module.finrank ℝ ℂ

theorem dimension : Module.finrank ℝ ℂ = 2 := by
  rw [Complex.equivRealProdLm.finrank_eq,Module.finrank_prod,Module.finrank_self]

def a := Real.sqrt (1/2)
theorem sqA : a^2 = 1/2 := Real.sq_sqrt (by norm_num)
theorem pos : 0 < a := Real.sqrt_pos.mpr (by norm_num)
theorem low : 2/3 < a := by nlinarith [pos,sqA]
theorem high : a < 1 := by nlinarith [sqA]

theorem length (x : ℂ) : ‖x‖^2 = x.re^2 + x.im^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]
theorem inBall (x : ℂ) : x ∈ closedBall (0:ℂ) 1 ↔ x.re^2+x.im^2 ≤ 1 := by
  rw [mem_closedBall,dist_zero_right,← length]
  constructor <;> intro h <;> nlinarith [norm_nonneg x]

/-- The sign of the dilation can be removed because the ball is symmetric.
    No assertion at a zero denominator. -/
theorem reverseScale (s : Finset ℂ) {ε : ℝ} (p : 1 < ε) :
    dilate s (1-ε) ↔ contained s (ε-1) := by
  rw [scale s (ε-1) (by linarith)]
  unfold dilate
  have eq : 1-ε=-(ε-1) := by ring
  rw [eq,inv_neg]
  constructor
  · intro h x hx
    have t : -x ∈ closedBall (0:ℂ) 1 := by simpa [mem_closedBall] using hx
    obtain ⟨y,hy,v⟩ := mem_smul_set.mp (h t)
    rw [neg_smul, neg_inj] at v
    exact mem_smul_set.mpr ⟨y,hy,v⟩
  · intro h x hx
    have t : -x ∈ closedBall (0:ℂ) 1 := by simpa [mem_closedBall] using hx
    obtain ⟨y,hy,v⟩ := mem_smul_set.mp (h t)
    exact mem_smul_set.mpr ⟨y,hy,by rw [neg_smul,v,neg_neg]⟩

theorem zeroDenom : ¬ statement 1 := by
  rintro ⟨s,_,_,h,_⟩
  obtain ⟨x,_,hx⟩ := mem_smul_set.mp (h (show (1:ℂ) ∈ closedBall 0 1 by simp))
  simp at hx

theorem small (ε : ℝ) (he : 0 < ε) (lt : ε < 1) : statement ε := (Nets.both ℂ he lt).1

theorem budget {ε : ℝ} (p : 1+a < ε) : (1+2/ε)^2 < 5 := by
  have lo : 5/3 < ε := by linarith [low]
  have t : 2/ε < 6/5 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  have pp : 0 < ε := by linarith
  nlinarith [show 0 < 2/ε by positivity]

def dot (u v : ℝ) : ℂ →L[ℝ] ℝ := u • Complex.reCLM + v • Complex.imCLM
theorem dotVal (u v : ℝ) (z : ℂ) : dot u v z = u*z.re + v*z.im := rfl

theorem achieves {s : Finset ℂ} {r : ℝ} (hr : 0 < r) (f : contained s r)
    (u v : ℝ) (unit : u^2+v^2=1) :
    ∃ y ∈ s, r ≤ u*y.re + v*y.im := by
  have h := (sampleRule s r hr).mp ((halfspaces s r).mp f)
  obtain ⟨y,hy,t⟩ := h (dot u v)
  refine ⟨y,hy,le_trans ?_ t⟩
  let z : ℂ := ⟨u,v⟩
  have len : ‖z‖ = 1 := by
    have b := length z
    change ‖z‖^2 = u^2 + v^2 at b
    nlinarith [norm_nonneg z]
  have val : dot u v z = 1 := by simpa [dotVal,z,sq] using unit
  have a₀ := (dot u v).le_opNorm z
  rw [val,len,norm_one,mul_one] at a₀
  exact le_mul_of_one_le_right hr.le a₀

end
end PaperLab.Plane
