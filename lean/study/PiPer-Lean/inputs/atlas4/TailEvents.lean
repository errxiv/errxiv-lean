import RankOne
open Finset
namespace TailEvents
theorem normalized (x y n k t : ℝ) :
    ((1 - x/Real.sqrt n ≥ Real.sqrt (k/n)+t) ↔
      x/Real.sqrt n ≤ 1-Real.sqrt (k/n)-t) ∧
    ((y/Real.sqrt n-1 ≥ Real.sqrt (k/n)+t) ↔
      y/Real.sqrt n ≥ 1+Real.sqrt (k/n)+t) := by
  constructor <;> constructor <;> intro h <;> linarith

theorem squareRule (r : ℝ) :
    (∀ s : ℝ, 0 ≤ s → 1-2*r ≤ s → (1-2*r)^2 ≤ s^2) ↔ r ≤ 1/2 := by
  constructor
  · intro h
    by_contra! b
    have a := h 0 le_rfl (by linarith)
    have d := sq_pos_of_ne_zero (by linarith : (1-2*r) ≠ 0)
    linarith
  · intro h s _ q
    exact pow_le_pow_left₀ (by linarith) q _
theorem bound (a b h q : ℝ) (aa : a ≤ q) (bb : b ≤ q) (meet : 0 ≤ h) :
    1-2*q ≤ 1-(a+b-h) := by linarith

theorem exactPrice (a b h q : ℝ) :
    1-q ≤ 1-(a+b-h) ↔ a+b-q ≤ h := by constructor <;> intro w <;> linarith

theorem disjoint (q : ℝ) (p : 0 < q) (m : q ≤ 1/2) :
    ∃ a b c d : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ a+b+c+d = 1 ∧
      a+c ≤ q ∧ b+c ≤ q ∧ d = 1-2*q ∧ d < 1-q := by
  exact ⟨q,q,0,1-2*q,p.le,p.le,le_rfl,by linarith,by ring,by linarith,by linarith,rfl,by linarith⟩
end TailEvents
