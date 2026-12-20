import TensorTail
open Real Finset
namespace TensorTail
noncomputable section
def centered (a : Law) := ∑ i ∈ a.s, a.w i * a.X i = 0
def skew (a v : ℝ) (p : 1 ≤ a) (q : 0 < v) : Law where
  Ω := Bool
  s := univ
  w b := if b then a/(a+1) else 1/(a+1)
  X b := if b then 1 else -a
  V := v
  M := a
  pos := q
  prob := by
    have e : 0 < a := by linarith
    intro i _
    split <;> positivity
  total := by
    have e : 0 < a := by linarith
    simp;field_simp
  cap := by
    intro i _
    cases i <;> simp [abs_of_nonneg (by linarith : 0 ≤ a),p]
  mp := by linarith
theorem skewCenter (a v : ℝ) (p : 1 ≤ a) (q : 0 < v) : centered (skew a v p q) := by
  have e : 0 < a := by linarith
  simp [skew,centered]
  field_simp

def shortExample := skew 2 (2/log (31/20)) (by norm_num)
  (div_pos (by norm_num) (Real.log_pos (by norm_num)))
def SymOnly (a : Law) := centered a ∧ ∀ t, 0 < t → two a t ≤ 2*rate a t

theorem r1 : rate shortExample 1 = 20/31 := by
  have u : 0 < log (31/20) := Real.log_pos (by norm_num)
  change exp (-(2*1^2)/(2/log (31/20))) = _
  rw [show -(2*1^2)/(2/log (31/20)) = -log (31/20) by field_simp;ring,Real.exp_neg,
    Real.exp_log (by norm_num)]
  norm_num

theorem r2 : rate shortExample 2 = (20/31)^4 := by
  rw [← r1,rate,rate,← exp_nat_mul]
  congr 1
  push_cast
  ring

theorem noninc (a : Law) (x y : ℝ) (p : 0 ≤ x) (q : x ≤ y) : rate a y ≤ rate a x :=
  exp_le_exp.mpr (div_le_div_of_nonneg_right (by nlinarith) a.pos.le)

theorem small : SymOnly shortExample := by
  refine ⟨skewCenter _ _ _ _,fun t p => ?_⟩
  have eq : two shortExample t =
      (if t ≤ 1 then 2/3 else 0)+(if t ≤ 2 then 1/3 else 0) := by
    change (∑ i : Bool, if t ≤ |if i then (1:ℝ) else -2| then
      (if i then (2:ℝ)/(2+1) else 1/(2+1)) else 0) = _
    norm_num

  rw [eq]
  by_cases a : t ≤ 1
  · rw [if_pos a,if_pos (show t ≤ 2 by linarith)]
    linarith [r1,noninc shortExample t 1 p.le a]
  rw [if_neg a]
  split
  · rename_i b
    linarith [r2,noninc shortExample t 2 p.le b]
  · rw [zero_add];exact mul_nonneg (by norm_num) (exp_pos _).le

theorem reflect : symmetric SymOnly := by
  intro a h
  refine ⟨?_,fun t p => ?_⟩
  · simpa [centered,flip,mul_neg,sum_neg_distrib] using h.1
  · simpa only [two,flip,abs_neg,rate] using h.2 t p

theorem noProduct : symmetric SymOnly ∧ bilateral SymOnly ∧ ¬upper SymOnly ∧ ¬replicate SymOnly := by
  have b : bilateral SymOnly := fun _ h => h.2
  have f : ¬upper SymOnly := by
    intro c
    have n := c _ small 1 one_pos
    rw [r1] at n
    change (∑ i : Bool, if 1 ≤ (if i then (1:ℝ) else -2) then
      (if i then (2:ℝ)/(2+1) else 1/(2+1)) else 0) ≤ 20/31 at n
    norm_num at n
  exact ⟨reflect,b,f,fun r => f ((iffBoth _ reflect r).mpr b)⟩
end
end TensorTail
