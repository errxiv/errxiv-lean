import HalfZero
open Real Set Filter HalfZero
namespace HalfPaper
noncomputable section
def objective (lam y x : ℝ) := (x-y)^2 + lam*√|x|
def B (μ y x : ℝ) := x + μ * (y-x)
def allFixed (μ y lam : ℝ) (H : ℝ → ℝ) :=
  ∀ x, (∀ t, objective lam y x ≤ objective lam y t) → x = H (B μ y x)
def admissible (μ : ℝ) := 0 < μ ∧ μ ≤ 1
def threshold (μ lam t : ℝ) := 0 < t ∧ 32*t^3 = 27*(lam*μ)^2

theorem coefficient (μ lam t : ℝ) :
    threshold μ lam t ↔ 0 < t ∧ (4*t)^3 = 54*(lam*μ)^2 := by
  unfold threshold
  constructor <;> rintro ⟨p,q⟩ <;> exact ⟨p,by linarith⟩

theorem unique (μ lam t u : ℝ) (p : threshold μ lam t) (q : threshold μ lam u) : t = u := by
  have t0 := p.1
  have u0 := q.1
  have e : (t-u)*(t^2+t*u+u^2) = 0 := by linarith [p.2,q.2]
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (ne_of_gt (by positivity)))

theorem endpoint :
    admissible 1 ∧ threshold 1 2 (3/2) ∧
    (∀ t, objective 2 (3/2) 1 ≤ objective 2 (3/2) t) ∧
    |B 1 (3/2) 1| = 3/2 ∧ (∀ H, ¬allFixed 1 (3/2) 2 H) := by
  have same : objective 2 (3/2) = cost 1 (3/2) := by ext x;simp [objective,cost]
  have w : ∀ t, objective 2 (3/2) 1 ≤ objective 2 (3/2) t := by rw [same]; exact tied.2.1
  refine ⟨by norm_num [admissible],by norm_num [threshold],w,?_,?_⟩
  · rw [abs_of_pos (by norm_num [B] : 0 < B 1 (3/2) 1)]
    norm_num [B]
  · intro H claim
    have v := claim 0 (by rw [same];exact tied.1)
    have e : B 1 (3/2) 0 = B 1 (3/2) 1 := by norm_num [B]
    rw [e,← claim 1 w] at v
    norm_num at v

theorem alwaysLocal (lam y : ℝ) (p : 0 < lam) : IsLocalMin (objective lam y) 0 := by
  let δ := lam/(2*|y|+1)
  have dp : 0 < δ := by unfold δ; positivity
  have e : δ * (2*|y|+1) = lam := div_mul_cancel₀ _ (by positivity)
  have v : 0 < δ^2 := by positivity
  apply Filter.Eventually.mono (Ioo_mem_nhds (neg_neg_of_pos v) v)
  rintro x ⟨l,u⟩
  have b := abs_lt.mpr (And.intro l u)
  have sx := Real.sq_sqrt (abs_nonneg x)
  have s : √|x| < δ := by nlinarith
  have r : 2*|y| * √|x| < lam := by nlinarith [abs_nonneg y]
  have t := mul_le_mul_of_nonneg_right r.le (Real.sqrt_nonneg |x|)
  rw [mul_assoc,← sq,sx] at t
  have m : y*x ≤ |y| * |x| := by rw [← abs_mul];exact le_abs_self _
  simp [objective]
  linarith [sq_nonneg x]

theorem interior :
    admissible (1/2) ∧ (1/2 : ℝ) < 1 ∧ threshold (1/2) 4 (3/2) ∧
    IsLocalMin (objective 4 4) 0 ∧ |B (1/2) 4 0| > 3/2 ∧
    objective 4 4 4 < objective 4 4 0 := by
  refine ⟨by norm_num [admissible],by norm_num,by norm_num [threshold],alwaysLocal _ _ (by norm_num),?_,?_⟩
  · norm_num [B]
  · have q : √4 = 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 4),Real.sqrt_nonneg 4]
    norm_num [objective,q]
end
end HalfPaper
