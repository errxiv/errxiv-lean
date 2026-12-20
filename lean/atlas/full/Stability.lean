import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- W2115139597 physical page 2, Theorem 1 (4), fixed A and fixed C.
   W2164094257 physical page 3, Theorem 2 (5)-(6), different converse.
   k=1, n=3, m=2. All three choices of singleton support are explicit. -/
namespace Stability
abbrev X := ℝ × ℝ × ℝ
noncomputable def A (x : X) := (x.1 - x.2.1, x.2.1 - x.2.2)
noncomputable def cost (x : X) := |x.1| + |x.2.1| + |x.2.2|
noncomputable def shift (x : X) (t : ℝ) : X := (x.1+t,x.2.1+t,x.2.2+t)
def optimal (x y : X) := A y = A x ∧ ∀ z, A z = A x → cost y ≤ cost z

theorem fiber (x y : X) : A y = A x ↔ ∃ t, y = shift x t := by
  constructor
  · intro H
    simp only [A,Prod.mk.injEq] at H
    refine ⟨y.1-x.1,?_⟩
    ext <;> simp only [shift] <;> linarith [H.1,H.2]
  · rintro ⟨t,rfl⟩
    simp only [A,shift,Prod.mk.injEq]
    constructor <;> ring

def best (a b c t : ℝ) := ∀ s : ℝ, |a+t|+|b+t|+|c+t| ≤ |a+s|+|b+s|+|c+s|

theorem middle (a b c : ℝ) (h : a ≤ b) (k : b ≤ c) : best a b c (-b) := by
  intro s
  rw [abs_of_nonpos (show a + -b ≤ 0 by linarith),add_neg_cancel,abs_zero,
    abs_of_nonneg (show 0 ≤ c + -b by linarith)]
  linarith [neg_le_abs (a+s),abs_nonneg (b+s),le_abs_self (c+s)]

theorem exists_best (a b c : ℝ) : ∃ t, best a b c t := by
  rcases le_total a b with ab|ba
  · rcases le_total b c with bc|cb
    · exact ⟨_,middle a b c ab bc⟩
    rcases le_total a c with ac|ca
    · exact ⟨-c,fun s => by linarith only [middle a c b ac cb s]⟩
    · exact ⟨-a,fun s => by linarith only [middle c a b ca ab s]⟩
  · rcases le_total a c with ac|ca
    · exact ⟨-a,fun s => by linarith only [middle b a c ba ac s]⟩
    rcases le_total b c with bc|cb
    · exact ⟨-c,fun s => by linarith only [middle b c a bc ca s]⟩
    · exact ⟨-b,fun s => by linarith only [middle c b a cb ba s]⟩

theorem opt_shift (x : X) (t : ℝ) :
    optimal x (shift x t) ↔ best x.1 x.2.1 x.2.2 t := by
  constructor
  · exact fun H s => H.2 _ ((fiber x _).mpr ⟨s,rfl⟩)
  · intro H
    refine ⟨(fiber x _).mpr ⟨t,rfl⟩,?_⟩
    intro z hz
    obtain ⟨s,rfl⟩ := (fiber x z).mp hz
    exact H s

theorem attained (x : X) : ∃ y, optimal x y := by
  obtain ⟨t,b⟩ := exists_best x.1 x.2.1 x.2.2
  exact ⟨_, (opt_shift x t).mpr b⟩

-- Holding the first coordinate out, every minimizer shifts by no more
-- than the larger absolute value among the other two coordinates.
theorem tail (a b c t : ℝ) (h : best a b c t) : |t| ≤ |b|+|c| := by
  have hb : |c+t| ≤ |c-b| := by
    have z := h (-b)
    have tri := abs_sub (a+t) (b+t)
    rw [show a+t-(b+t) = a-b by ring] at tri
    simp only [← sub_eq_add_neg,sub_self,abs_zero] at z
    linarith
  have hc : |b+t| ≤ |b-c| := by
    have z := h (-c)
    have tri := abs_sub (a+t) (c+t)
    rw [show a+t-(c+t) = a-c by ring] at tri
    simp only [← sub_eq_add_neg,sub_self,abs_zero] at z
    linarith
  rw [abs_sub_comm b c] at hc
  have e := abs_le.mp hb
  have f := abs_le.mp hc
  apply abs_le.mpr
  rcases le_total b c with bc|cb
  · rw [abs_of_nonneg (sub_nonneg.mpr bc)] at e f
    constructor <;> linarith [e.2,f.1,le_abs_self c,neg_le_abs b,abs_nonneg b,abs_nonneg c]
  · rw [abs_of_nonpos (sub_nonpos.mpr cb)] at e f
    constructor <;> linarith [e.1,f.2,le_abs_self b,neg_le_abs c,abs_nonneg b,abs_nonneg c]

def tails (x : X) (R e : ℝ) :=
  e ≤ R*(|x.2.1|+|x.2.2|) ∧ e ≤ R*(|x.1|+|x.2.2|) ∧ e ≤ R*(|x.1|+|x.2.1|)
def stable (C : ℝ) := ∀ x y, optimal x y → tails x (2*(C+1)/(C-1)) (cost (x-y))
def nsp (C : ℝ) := ∀ w : X, A w = (0,0) →
  C*|w.1| ≤ |w.2.1|+|w.2.2| ∧ C*|w.2.1| ≤ |w.1|+|w.2.2| ∧ C*|w.2.2| ≤ |w.1|+|w.2.1|
theorem error (x : X) (t : ℝ) : cost (x-shift x t) = 3*|t| := by
  simp [cost,shift]; ring

theorem all_minimizers (x y : X) (h : optimal x y) : tails x 3 (cost (x-y)) := by
  obtain ⟨t,rfl⟩ := (fiber x y).mp h.1
  have b := (opt_shift x t).mp h
  rw [error]
  have l := tail _ _ _ _ b
  have m := tail x.2.1 x.1 x.2.2 t (fun s => by linarith only [b s])
  have r := tail x.2.2 x.1 x.2.1 t (fun s => by linarith only [b s])
  exact ⟨by linarith,by linarith,by linarith⟩

theorem fixed_reverse_fails : stable 5 ∧ ¬ nsp 5 := by
  constructor
  · intro x y h
    rw [show (2:ℝ)*(5+1)/(5-1) = 3 by norm_num]
    exact all_minimizers x y h
  · intro H
    have a := (H (1,1,1) (by simp [A])).1
    norm_num at a

theorem sharp (R : ℝ) (h : ∀ x y, optimal x y → tails x R (cost (x-y))) : 3 ≤ R := by
  let x : X := (1,1,0)
  have b : best 1 1 0 (-1) := fun s => by
    linarith only [middle 0 1 1 (by norm_num) le_rfl s]
  have l := (h x _ ((opt_shift x (-1)).mpr b)).1
  rw [error] at l
  simpa [x] using l
end Stability

namespace Stability
-- The extra competitor admitted by the stronger quantifier is not optimal.
theorem separator :
    ∃ x y z, A y = A x ∧ A z = A x ∧ cost y = cost x ∧ cost z < cost y ∧
      cost (x-y) > 3*(|x.2.1|+|x.2.2|) := by
  refine ⟨(-1,-1/4,-1/4),(0,3/4,3/4),(-3/4,0,0),?_⟩
  norm_num [A,cost,abs_of_nonneg (show (0:ℝ) ≤ 3/4 by norm_num),abs_of_nonneg (show (0:ℝ) ≤ 1/4 by norm_num)]
end Stability
