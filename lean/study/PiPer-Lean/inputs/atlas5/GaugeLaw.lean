import SparkLink
import TopP
open Finset RangeCert
namespace GaugeLaw
noncomputable section
structure Good (f : ℝ → ℝ) : Prop where
  zero : f 0 = 0
  inc : ∀ a b : ℝ, 0 ≤ a → a ≤ b → f a ≤ f b
  nonzero : ∃ b : ℝ, 0 < b ∧ f b ≠ 0
  rel : ∀ a b : ℝ, 0 < a → a ≤ b → f b/b ≤ f a/a

theorem linear : Good id := by
  refine ⟨rfl,fun _ _ _ h => h,⟨1,one_pos,one_ne_zero⟩,?_⟩
  intro a b p q
  simp only [id,div_self p.ne',div_self (p.trans_le q).ne',le_refl]

theorem count : Good (fun x => if x = 0 then 0 else 1) := by
  refine ⟨by simp,?_,⟨1,by norm_num⟩,?_⟩
  · intro a b p q
    by_cases z : a = 0
    · rw [if_pos z];split <;> norm_num
    rw [if_neg z,if_neg ((lt_of_le_of_ne p (Ne.symm z)).trans_le q).ne']
  · intro a b p q
    rw [if_neg (p.trans_le q).ne',if_neg p.ne']
    exact one_div_le_one_div_of_le p q

variable {f : ℝ → ℝ}
theorem Good.nonneg (h : Good f) {a : ℝ} (p : 0 ≤ a) : 0 ≤ f a :=
  h.zero ▸ h.inc _ _ le_rfl p

theorem Good.cross (h : Good f) {a b : ℝ} (p : 0 ≤ a) (q : a ≤ b) :
    f b * a ≤ b * f a := by
  rcases p.eq_or_lt with e|e
  · rw [← e,h.zero,mul_zero,mul_zero]
  rw [mul_comm b]
  exact (div_le_div_iff₀ (e.trans_le q) e).mp (h.rel _ _ e q)

theorem Good.positive (h : Good f) {a : ℝ} (p : 0 < a) : 0 < f a := by
  obtain ⟨b,u,v⟩ := h.nonzero
  have w := (h.nonneg u.le).lt_of_ne (Ne.symm v)
  rcases le_total b a with e|e
  · exact w.trans_le (h.inc _ _ u.le e)
  exact pos_of_mul_pos_right ((mul_pos w p).trans_le (h.cross p.le e)) u.le

theorem Good.subadd (h : Good f) {a b : ℝ} (p : 0 ≤ a) (q : 0 ≤ b) :
    f (a+b) ≤ f a + f b := by
  rcases (add_nonneg p q).eq_or_lt with e|e
  · rw [← e,h.zero]
    exact add_nonneg (h.nonneg p) (h.nonneg q)
  apply le_of_mul_le_mul_left _ e
  rw [mul_add,mul_comm (a+b) (f (a+b)),mul_add]
  exact add_le_add (h.cross p (by linarith)) (h.cross q (by linarith))

theorem Good.back (h : Good f) (a b : ℝ) :
    f |a| ≤ f |b| + f |b-a| :=
  (h.inc _ _ (abs_nonneg _) (by simpa using abs_sub b (b-a))).trans
    (h.subadd (abs_nonneg _) (abs_nonneg _))

variable {I : Type} [Fintype I] [DecidableEq I]
def mass (g : ℝ → ℝ) (x : I → ℝ) (s : Finset I) := ∑ i ∈ s,g |x i|

theorem topCross (h : Good f) (x : I → ℝ) (s : Finset I) (m : Hard.largest x s) :
    mass f x s * cost x sᶜ ≤ cost x s * mass f x sᶜ := by
  unfold cost mass
  rw [sum_mul,sum_mul]
  apply sum_le_sum
  intro i hi
  rw [mul_sum,mul_sum]
  exact sum_le_sum fun j hj => h.cross (abs_nonneg _) (m i hi j (mem_compl.mp hj))

omit [Fintype I] in
theorem select (h : Good f) (x : I → ℝ) (s : Finset I) (m : Hard.largest x s)
    (t : Finset I) (b : t.card ≤ s.card) : mass f x t ≤ mass f x s := by
  let v := fun i => f |x i|
  have u : Hard.largest v s := by
    intro i hi j hj
    simp only [v,abs_of_nonneg (h.nonneg (abs_nonneg _))]
    exact h.inc _ _ (abs_nonneg _) (m i hi j hj)
  simpa only [v,Uniform.M,mass,abs_of_nonneg (h.nonneg (abs_nonneg _))] using Hard.select v s u t b

theorem tilt (h : Good f) (x : I → ℝ) (s : Finset I) (m : Hard.largest x s)
    {r : ℝ} (u : cost x s ≤ r*cost x sᶜ) :
    mass f x s ≤ r * mass f x sᶜ := by
  have p : 0 ≤ cost x sᶜ := sum_nonneg fun _ _ => abs_nonneg _
  rcases p.eq_or_lt with e|e
  · rw [← e,mul_zero] at u
    have z : cost x univ = 0 := by
      rw [← RangeCert.split x s,← e,add_zero]
      exact le_antisymm u (sum_nonneg fun _ _ => abs_nonneg _)
    have eq : x = 0 := by
      ext i
      exact abs_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (x j))).mp z i (mem_univ _))
    simp [eq,mass,h.zero]
  apply le_of_mul_le_mul_right _ e
  apply (topCross h x s m).trans
  have q : 0 ≤ mass f x sᶜ := sum_nonneg fun _ _ => h.nonneg (abs_nonneg _)
  exact (mul_le_mul_of_nonneg_right u q).trans_eq (by ring)
end
end GaugeLaw
