import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
namespace StageChoice
noncomputable section
variable {I : Type} (step : ℕ → ℝ → I → ℝ) (pick : ℕ → ℝ → I)
def best (n : ℕ) (s : ℝ) := step n s (pick n s)
def least := ∀ n s i, best step pick n s ≤ step n s i
def greedy (s : ℝ) : ℕ → ℝ
  | 0 => s
  | n+1 => best step pick n (greedy s n)
def run (s : ℝ) (a : ℕ → I) : ℕ → ℝ
  | 0 => s
  | n+1 => step n (run s a n) (a n)
theorem common (l : least step pick) (m : ∀ n, Monotone (best step pick n))
    (s : ℝ) (a : ℕ → I) (n : ℕ) : greedy step pick s n ≤ run step s a n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (m n ih).trans (l n _ (a n))

theorem criterion (l : least step pick) :
    (∀ n, Monotone (best step pick n)) ↔
    (∀ n x y i, x ≤ y → best step pick n x ≤ step n y i) := by
  constructor
  · intro h n x y i xy
    exact (h n xy).trans (l n _ i)
  · intro h n x y xy
    exact h n x y (pick n y) xy

theorem leastNecessary (h : ∀ n x y i, x ≤ y → best step pick n x ≤ step n y i) :
    least step pick := fun n x i => h n x x i le_rfl

-- The preferred initial action gives state 0 then terminal loss 1.
def reverseStep (n : ℕ) (s : ℝ) (i : Bool) := if n=0 then (if i then 1 else 0) else 1-s
theorem failure : least reverseStep (fun _ _ => false) ∧
    run reverseStep 0 (fun _ => true) 2 < greedy reverseStep (fun _ _ => false) 0 2 := by
  constructor
  · intro n s i
    cases i <;> by_cases a : n=0 <;> simp [best,reverseStep,a]
  · norm_num [run,greedy,reverseStep,best]

theorem atMostOne {E : Type} [AddCommGroup E] [Module ℝ E] (f : E → ℝ)
    (h : StrictConvexOn ℝ Set.univ f) {x y : E} (p : ∀ z, f x ≤ f z) (q : ∀ z, f y ≤ f z) :
    x=y := by
  by_contra ne
  have v := h.2 (Set.mem_univ x) (Set.mem_univ y) ne (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  simp only [smul_eq_mul] at v
  linarith [p ((1/2:ℝ) • x + (1/2:ℝ) • y), q x]
end
end StageChoice
