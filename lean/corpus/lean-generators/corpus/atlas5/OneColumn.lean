import Spectral
open Real Orders
namespace OneColumn
noncomputable section
abbrev V := Fin 5 → ℝ
def clean : V := fun i => if i=0 then 1 else 0
def obs (x : V) : ℝ := ∑ i, x i
def penalty (x : V) : ℝ := ∑ i, √|x i|
def cost (x : V) := (obs x-5/4)^2 + penalty x
def coordinate (t u : ℝ) := (t-u)^2 + (1/10)*√|t|
def pre (x : V) (i : Fin 5) := x i - (1/10)*(obs x-5/4)
def proxStep (x y : V) := ∀ i t, coordinate (y i) (pre x i) ≤ coordinate t (pre x i)

theorem compress (x : V) : √|obs x| ≤ penalty x := by
  have a (u v : ℝ) : √|u+v| ≤ √|u| + √|v| := by
    apply (sq_le_sq₀ (sqrt_nonneg _) (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))).mp
    rw [Real.sq_sqrt (abs_nonneg _)]
    nlinarith [Real.sq_sqrt (abs_nonneg u),Real.sq_sqrt (abs_nonneg v),
      abs_add_le u v,mul_nonneg (sqrt_nonneg |u|) (sqrt_nonneg |v|)]
  suffices ∀ s : Finset (Fin 5), √|∑ i ∈ s,x i| ≤ ∑ i ∈ s, √|x i| from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.sum_insert h,Finset.sum_insert h]
    exact (a _ _).trans (add_le_add_left ih _)

theorem scalar (t a : ℝ) (l : 0 ≤ a) (b : a ≤ 1) :
    (1-(1+a/4))^2+a ≤ (t-(1+a/4))^2+a*√|t| := by
  let s := √|t|
  have p : 0 ≤ s := sqrt_nonneg _
  have h : (1-(1+a/4))^2+a ≤ (s^2-(1+a/4))^2+a*s := by
    have c : 0 ≤ (s+1)^2-a/2 := by nlinarith
    linarith [mul_nonneg (sq_nonneg (s-1)) c]
  have hs : s^2 = |t| := Real.sq_sqrt (abs_nonneg t)
  rw [hs] at h
  change _ ≤ _ + a*s
  apply h.trans
  apply add_le_add_right
  nlinarith [sq_abs t,le_abs_self t,mul_le_mul_of_nonneg_left (le_abs_self t) l]

theorem minimizer (x : V) : cost clean ≤ cost x := by
  have e : cost clean = 17/16 := by norm_num [cost,obs,penalty,clean,Fin.sum_univ_succ]
  rw [e,cost]
  have h := scalar (obs x) 1 zero_le_one le_rfl
  linarith [compress x]

theorem zero (t : ℝ) : coordinate 0 (1/40) ≤ coordinate t (1/40) := by
  let s := √|t|
  have p : 0 ≤ s := sqrt_nonneg _
  have hs : s^2 = |t| := Real.sq_sqrt (abs_nonneg t)
  have h : s^2/20 ≤ s^2*s^2+s/10 := by
    rcases le_total s 2 with g | g
    · nlinarith [sq_nonneg (s^2)]
    · nlinarith [mul_nonneg (sq_nonneg s) (show 0 ≤ s^2-1 by nlinarith)]
  rw [hs,← sq, sq_abs] at h
  simp only [coordinate,abs_zero,sqrt_zero]
  change _ ≤ _ + _*s
  linarith [le_abs_self t]

theorem fixed : proxStep clean clean := by
  have v : obs clean = 1 := by simp [obs,clean]
  intro i t
  unfold pre
  rw [v]
  by_cases h : i = 0
  · simp only [clean,if_pos h,coordinate,abs_one,sqrt_one]
    linarith [scalar t (1/10) (by norm_num) (by norm_num)]
  · simp only [clean,if_neg h]
    norm_num
    exact zero t

theorem uniqueSupport : (Finset.univ.filter (fun i => clean i ≠ 0)) = {0} := by
  ext i
  simp [clean]

theorem realized : (∀ x, cost clean ≤ cost x) ∧ proxStep clean clean ∧
    0 < (1/10:ℝ) ∧ (1/10:ℝ) < 1/5 ∧ RIP copies 1 (1/10) ∧
    ¬certificate copies 1 5 (1/2) :=
  ⟨minimizer,fixed,by norm_num,by norm_num,failureOne.2.2.2.1,failureOne.2.2.2.2.2.2⟩
end
end OneColumn
