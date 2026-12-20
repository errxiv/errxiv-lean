import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
open Finset Complex
open scoped ComplexConjugate
namespace CircleGrid
noncomputable section
def phase (N : ℕ) := Complex.exp (2*(Real.pi : ℂ)*I / N)
def atGrid (N j : ℕ) := phase N ^ j

theorem unit (N j : ℕ) : ‖atGrid N j‖ = 1 := by
  have h : ‖phase N‖ = 1 := by
    convert Complex.norm_exp_ofReal_mul_I (2*Real.pi/N) using 2
    unfold phase
    push_cast
    ring_nf
  simp [atGrid,h]

theorem period {N : ℕ} (p : 0 < N) : phase N ^ N = 1 := by
  have t : (N:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  rw [phase,← Complex.exp_nat_mul,mul_div_cancel₀ _ t,Complex.exp_two_pi_mul_I]

theorem diff {N a b : ℕ} (ha : a < N) (hb : b < N) (ne : a ≠ b) :
    phase N ^ a ≠ phase N ^ b := by
  intro eq
  rw [phase,← Complex.exp_nat_mul,← Complex.exp_nat_mul] at eq
  obtain ⟨z,h⟩ := Complex.exp_eq_exp_iff_exists_int.mp eq
  have nz : (N:ℂ) ≠ 0 := by exact_mod_cast (show 0 < N by omega).ne'
  have pi : 2 * (Real.pi:ℂ) * I ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have c : (a:ℂ) = b + z * (N:ℂ) := by
    apply mul_right_cancel₀ pi
    field_simp at h
    linear_combination h
  have d : (a:ℤ) = b + z * (N:ℤ) := by exact_mod_cast c
  rcases lt_trichotomy z 0 with u|u|u
  · have w := mul_le_mul_of_nonneg_right (show z ≤ -1 by omega) (Int.natCast_nonneg N)
    linarith
  · subst z;omega
  · have w := mul_le_mul_of_nonneg_right (show 1 ≤ z by omega) (Int.natCast_nonneg N)
    linarith

theorem ortho {N a b : ℕ} (ha : a < N) (hb : b < N) :
    ∑ j ∈ range N, atGrid N j ^ a * conj (atGrid N j ^ b) =
      if a = b then (N:ℂ) else 0 := by
  by_cases e : a = b
  · subst b
    simp only [Complex.mul_conj',norm_pow,unit]
    simp
  rw [if_neg e]
  let q := phase N ^ a * conj (phase N ^ b)
  have nz : q ≠ 1 := by
    intro h
    apply diff ha hb e
    have u : conj (phase N ^ b) * phase N ^ b = 1 := by
      change conj (atGrid N b) * atGrid N b = 1
      simp [Complex.conj_mul',unit]
    rw [← one_mul (phase N ^ b),← h]
    unfold q
    rw [mul_assoc,u,mul_one]
  have one : q ^ N = 1 := by
    have p := period (show 0 < N by omega)
    unfold q
    rw [mul_pow,← map_pow,pow_right_comm,pow_right_comm (phase N) b N,p]
    simp
  have zero := geom_sum_mul q N
  rw [one,sub_self] at zero
  have v : ∑ j ∈ range N,q^j = 0 := (mul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr nz)
  refine Eq.trans (sum_congr rfl ?_) v
  intro j _
  unfold atGrid q
  rw [mul_pow,← map_pow,pow_right_comm,pow_right_comm (phase N) j b]
end
end CircleGrid
