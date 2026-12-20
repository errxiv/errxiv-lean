import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

-- Common layer: p = target, q = draft, single token only.

namespace SpecMass

def acceptMass (p q : ℝ) : ℝ := min p q

def residual (p q : ℝ) : ℝ := max (p - q) 0

-- Accepted mass and positive residual are complementary.
theorem accept_add_residual (p q : ℝ) :
    acceptMass p q + residual p q = p := by
  unfold acceptMass residual
  rcases le_total p q with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]
    ring
  · rw [min_eq_right h, max_eq_left (by linarith)]
    ring

theorem residual_nonneg (p q : ℝ) : 0 ≤ residual p q := by
  unfold residual
  exact le_max_right (p - q) 0

def totalAccept {ι : Type*} (s : Finset ι) (p q : ι → ℝ) : ℝ :=
  ∑ x ∈ s, acceptMass (p x) (q x)

def totalResidual {ι : Type*} (s : Finset ι) (p q : ι → ℝ) : ℝ :=
  ∑ x ∈ s, residual (p x) (q x)

theorem totalAccept_add_totalResidual {ι : Type*}
    (s : Finset ι) (p q : ι → ℝ) (hp : ∑ x ∈ s, p x = 1) :
    totalAccept s p q + totalResidual s p q = 1 := by
  unfold totalAccept totalResidual
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ x ∈ s,
      acceptMass (p x) (q x) + residual (p x) (q x) = p x := by
    intro x _
    exact accept_add_residual (p x) (q x)
  rw [Finset.sum_congr rfl hterm, hp]

-- Shared zero-residual fact: needs nonnegativity and membership.
theorem residual_eq_zero_of_totalResidual_eq_zero {ι : Type*}
    (s : Finset ι) (p q : ι → ℝ) {x : ι} (hx : x ∈ s)
    (h : totalResidual s p q = 0) : residual (p x) (q x) = 0 := by
  have hnonneg : ∀ y ∈ s, 0 ≤ residual (p y) (q y) := by
    intro y _
    exact residual_nonneg (p y) (q y)
  unfold totalResidual at h
  rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg] at h
  exact h x hx

end SpecMass
