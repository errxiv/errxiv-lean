import LocalGap
open Real Set Filter
namespace HalfZero
noncomputable section
variable (a y : ℝ)
def cost (x : ℝ) := (x-y)^2 + (2*a^3)*√|x|
def cutoff (a : ℝ) := 3*a^2/2
def wins (x : ℝ) := ∀ t, cost a y x ≤ cost a y t
def strict := ∀ x, x ≠ 0 → cost a y 0 < cost a y x
def tests := cost a y 0 ≤ cost a y (a^2) ∧ cost a y 0 ≤ cost a y (-(a^2))
def protects := cost a y 0 < cost a y (a^2) ∧ cost a y 0 < cost a y (-(a^2))

theorem gap (x : ℝ) :
    cost a y x - cost a y 0 =
    √|x| * (√|x| - a)^2 * (√|x| + 2*a) + 2 * (cutoff a*|x| - y*x) := by
  simp [cost,cutoff]
  set t := √|x|
  have c : t^2 = |x| := Real.sq_sqrt (abs_nonneg _)
  have e : t^4 = x^2 := by rw [show t^4=(t^2)^2 by ring,c,sq_abs]
  linarith [congrArg (fun u => a^2*u) c]

theorem compare (pa : 0 < a) (x : ℝ) :
    2 * ((cutoff a - |y|) * |x|) ≤ cost a y x - cost a y 0 := by
  rw [gap]
  have h : y*x ≤ |y| * |x| := by rw [← abs_mul];exact le_abs_self _
  nlinarith [show 0 ≤ √|x| * (√|x|-a)^2 * (√|x| + 2*a) by positivity]

theorem trial (pa : 0 < a) :
    cost a y (a^2) - cost a y 0 = (cutoff a-y)*(2*a^2) ∧
    cost a y (-(a^2)) - cost a y 0 = (cutoff a+y)*(2*a^2) := by
  simp [gap,abs_of_nonneg (sq_nonneg a),Real.sqrt_sq pa.le]
  constructor <;> ring

theorem necessary : wins a y 0 → tests a y := fun w => ⟨w _,w _⟩

theorem condition (pa : 0 < a) : tests a y → |y| ≤ cutoff a := by
  rintro ⟨p,q⟩
  have s := (trial a y pa)
  have u : 0 < 2*a^2 := by positivity
  exact abs_le.mpr ⟨by nlinarith [nonneg_of_mul_nonneg_left (s.2 ▸ sub_nonneg.mpr q) u],
    by nlinarith [nonneg_of_mul_nonneg_left (s.1 ▸ sub_nonneg.mpr p) u]⟩

theorem sufficient (pa : 0 < a) : |y| ≤ cutoff a → wins a y 0 := by
  intro p x
  linarith [compare a y pa x,mul_nonneg (sub_nonneg.mpr p) (abs_nonneg x)]

theorem smaller (pa : 0 < a) : |y| < cutoff a → strict a y := by
  intro p x ne
  linarith [compare a y pa x,mul_pos (sub_pos.mpr p) (abs_pos.mpr ne)]

theorem guard (pa : 0 < a) : strict a y → protects a y := by
  intro s
  exact ⟨s _ (by positivity),s _ (neg_ne_zero.mpr (by positivity))⟩

theorem required (pa : 0 < a) : protects a y → |y| < cutoff a := by
  rintro ⟨p,q⟩
  have s := trial a y pa
  have u : 0 ≤ 2*a^2 := by positivity
  rw [← sub_pos,s.1] at p
  rw [← sub_pos,s.2] at q
  exact abs_lt.mpr ⟨by linarith [pos_of_mul_pos_left q u],by linarith [pos_of_mul_pos_left p u]⟩

theorem forget : strict a y → wins a y 0 := by
  intro s x
  rcases eq_or_ne x 0 with e|ne
  · exact le_of_eq (congrArg _ e.symm)
  · exact (s x ne).le

theorem tied : wins 1 (3/2) 0 ∧ wins 1 (3/2) 1 ∧ ¬strict 1 (3/2) := by
  have z := sufficient 1 (3/2) one_pos (by norm_num [cutoff,abs_of_pos (show (0:ℝ)<3/2 by norm_num)])
  have e : cost 1 (3/2) 0 = cost 1 (3/2) 1 := by norm_num [cost]
  exact ⟨z,fun t => e.ge.trans (z t),fun s => (ne_of_lt (s 1 one_ne_zero)) e⟩

theorem localExample : IsLocalMin (cost 1 2) 0 ∧ cutoff 1 < |(2:ℝ)| ∧ ¬wins 1 2 0 := by
  have b : cutoff 1 < |(2:ℝ)| := by norm_num [cutoff]
  refine ⟨?_,b,fun w => (not_le.mpr b) (condition 1 2 one_pos (necessary 1 2 w))⟩
  apply Filter.Eventually.mono (Ioo_mem_nhds (show (-1/4:ℝ) < 0 by norm_num) (show (0:ℝ) < 1/4 by norm_num))
  rintro x ⟨l,u⟩
  have v : |x| ≤ 1/4 := abs_le.mpr ⟨by linarith,u.le⟩
  have t : √|x| ≤ 1/2 := by nlinarith [Real.sq_sqrt (abs_nonneg x)]
  simp [cost]
  nlinarith [Real.sq_sqrt (abs_nonneg x),le_abs_self x,
    mul_nonneg (sub_nonneg.mpr t) (Real.sqrt_nonneg |x|)]
end
end HalfZero
