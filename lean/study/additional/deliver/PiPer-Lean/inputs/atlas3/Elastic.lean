import Fused
import Shared
import Mathlib.Tactic.FieldSimp

namespace Elastic
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
-- At x, increases of the smooth part have the form R(h) - c.h.
-- R is any nonnegative homogeneous quadratic remainder.
structure Data (I : Type) where
  x : I → ℝ
  c : I → ℝ
  w : ℝ
  pos : 0 ≤ w
  R : (I → ℝ) → ℝ
  nonneg : ∀ h, 0 ≤ R h
  scale : ∀ (t : ℝ) h, R (fun i => t * h i) = t^2 * R h
variable (d : Data I)
def gap (h : I → ℝ) := d.R h + ∑ i, SparseQP.slack d.c d.x h d.w i
def optimal := ∀ h, 0 ≤ gap d h
def lineTest := ∀ i : I, ∀ b : ℝ, 0 ≤ gap d (fun j => if j = i then b else 0)
def support := ∀ i z, d.w * |d.x i| + d.c i * (z-d.x i) ≤ d.w * |z|
def balance := ∀ i, |d.c i| ≤ d.w ∧ d.c i * d.x i = d.w * |d.x i|
def fixed := ∀ i, Fused.soft d.w (d.x i + d.c i) = d.x i
def coordinate := ∀ i, (d.x i = 0 → |d.c i| ≤ d.w) ∧
  (0 < d.x i → d.c i = d.w) ∧ (d.x i < 0 → d.c i = -d.w)

omit [Fintype I] [DecidableEq I] in
theorem slopes (w c x : ℝ) (cond : ∀ z, w * |x| + c * (z-x) ≤ w * |z|) :
    |c| ≤ w ∧ c*x = w*|x| := by
  have a := cond 0
  have b := cond (2*x)
  rw [abs_zero] at a
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at b
  have eq : c*x = w*|x| := by linarith
  have y := cond 1
  have z := cond (-1)
  rw [abs_one] at y
  rw [abs_neg,abs_one] at z
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩, eq⟩

omit [Fintype I] [DecidableEq I] in
theorem boxRule : support d ↔ balance d := by
  refine ⟨fun h i => slopes _ _ _ (h i),?_⟩
  intro h i z
  have a := mul_le_mul_of_nonneg_right (h i).1 (abs_nonneg z)
  rw [← abs_mul] at a
  linarith [(le_abs_self _).trans a,(h i).2]

omit [Fintype I] [DecidableEq I] in
theorem fixedRule : support d ↔ fixed d := by
  constructor
  · intro g i
    let u := Fused.soft d.w (d.x i + d.c i)
    have a := Fused.threshold d.pos (d.x i + d.c i) (d.x i)
    change d.w * |u| + (d.x i + d.c i-u)*(d.x i-u) ≤ d.w * |d.x i| at a
    change u = d.x i
    nlinarith [g i u,sq_nonneg (d.x i-u)]
  · intro f i z
    have b := Fused.threshold d.pos (d.x i+d.c i) z
    dsimp only at b
    rw [f i,add_sub_cancel_left] at b
    exact b

omit [Fintype I] [DecidableEq I] in
theorem coord : balance d ↔ coordinate d := by
  constructor
  · intro h i
    have a := (h i).2
    refine ⟨fun _ => (h i).1, fun p => ?_, fun n => ?_⟩
    · rwa [abs_of_pos p,mul_left_inj' p.ne'] at a
    · rw [abs_of_neg n,mul_neg,← neg_mul,mul_left_inj' n.ne] at a
      exact a
  · intro h i
    rcases lt_trichotomy (d.x i) 0 with p|p|p
    · rw [(h i).2.2 p,abs_neg,abs_of_nonneg d.pos,abs_of_neg p]
      exact ⟨le_rfl,by ring⟩
    · exact ⟨(h i).1 p,by simp [p]⟩
    · rw [(h i).2.1 p,abs_of_pos p,abs_of_nonneg d.pos]
      exact ⟨le_rfl,rfl⟩

omit [DecidableEq I] in
theorem upper : support d → optimal d := by
  intro a h
  apply add_nonneg (d.nonneg h)
  apply Finset.sum_nonneg
  intro i _
  unfold SparseQP.slack
  linarith [a i (d.x i+h i)]

theorem restrict : optimal d → lineTest d := fun a _ _ => a _

theorem lineRule : lineTest d → support d := by
  intro a i z
  let h : I → ℝ := fun j => if j=i then z-d.x i else 0
  let b := d.w*|d.x i| + d.c i*(z-d.x i) - d.w*|z|
  by_contra! fail
  have bp : 0 < b := sub_pos.mpr fail
  let t := b/(d.R h + b)
  have pos := add_pos_of_nonneg_of_pos (d.nonneg h) bp
  have tp : 0 < t := div_pos bp pos
  have tl : t ≤ 1 := (div_le_one pos).mpr (le_add_of_nonneg_left (d.nonneg h))
  have eq : t*(d.R h + b) = b := div_mul_cancel₀ b pos.ne'
  have e : (fun j => if j=i then t*(z-d.x i) else (0:ℝ)) =
      fun j => t*h j := by funext j; by_cases hj : j=i <;> simp [h,hj]
  have v := a i (t*(z-d.x i))
  rw [e,gap,d.scale,Finset.sum_eq_single i] at v
  · simp only [SparseQP.slack,h,if_pos] at v
    have cv : |d.x i+t*(z-d.x i)| ≤ (1-t)*|d.x i|+t*|z| := by
      rw [show d.x i+t*(z-d.x i) = (1-t)*d.x i+t*z by ring]
      simpa [abs_mul,abs_of_nonneg (sub_nonneg.mpr tl),abs_of_pos tp] using
        abs_add_le ((1-t)*d.x i) (t*z)
    have neg : t*d.R h < b := by nlinarith [mul_pos tp bp]
    have q := mul_lt_mul_of_pos_left neg tp
    have r := mul_le_mul_of_nonneg_left cv d.pos
    unfold b at q
    linarith
  · intro j _ ne
    simp [SparseQP.slack,h,ne]
  · simp
end
end Elastic
