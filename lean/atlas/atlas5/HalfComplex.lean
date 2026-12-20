import HalfFix
import Mathlib.Analysis.Complex.Basic
open HalfZero Real
namespace HalfComplex
noncomputable section

def costC (x : ℂ) := ‖x - (3/2:ℂ)‖^2 + 2*√‖x‖
def input (x : ℂ) := x + (1:ℂ) * ((3/2:ℂ)-x)

theorem lower (x : ℂ) : 9/4 ≤ costC x := by
  have e : ‖(3/2:ℂ)‖ = 3/2 := by norm_num [norm_div]
  have h := abs_norm_sub_norm_le x (3/2:ℂ)
  rw [e] at h
  have v := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at v
  have w := tied.1 ‖x‖
  norm_num [HalfZero.cost,abs_of_nonneg (norm_nonneg _)] at w
  unfold costC
  linarith

theorem collision :
    (∀ x, costC 0 ≤ costC x) ∧ (∀ x, costC 1 ≤ costC x) ∧
    input 0 = input 1 ∧ ‖input 1‖ = 3/2 ∧
    ¬∃ H : ℂ → ℂ, ∀ x, (∀ t, costC x ≤ costC t) → x = H (input x) := by
  have z : costC 0 = 9/4 := by norm_num [costC,norm_div]
  have u : costC 1 = 9/4 := by
    rw [costC,show (1:ℂ)-3/2= -(1/2) by ring]
    norm_num [norm_div]
  have f : ∀ x, costC 0 ≤ costC x := fun x => z.le.trans (lower x)
  have g : ∀ x, costC 1 ≤ costC x := fun x => u.le.trans (lower x)
  have eq : input 0 = input 1 := by unfold input;ring
  refine ⟨f,g,eq,?_,?_⟩
  · rw [← eq]
    norm_num [input,norm_div]
  · rintro ⟨H,p⟩
    have h := p 0 f
    rw [eq,← p 1 g] at h
    exact zero_ne_one h
end
end HalfComplex
