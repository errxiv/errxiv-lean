import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section
namespace Attention

variable {I : Type*}

def dot {d : ℕ} (q k : Fin d → ℝ) : ℝ := ∑ j, q j * k j

def logit {d : ℕ} (q k : Fin d → ℝ) : ℝ := dot q k / Real.sqrt d

def mass (A : Finset I) (z : I → ℝ) : ℝ := ∑ i ∈ A, Real.exp (z i)

def weight (A : Finset I) (z : I → ℝ) (i : I) : ℝ :=
  Real.exp (z i) / mass A z

/-- A single output coordinate. Restricting A models exact exclusion before softmax. -/
def readout (A : Finset I) (z v : I → ℝ) : ℝ := ∑ i ∈ A, weight A z i * v i

def head {d : ℕ} (A : Finset I) (q : Fin d → ℝ) (keys : I → Fin d → ℝ)
    (value : I → ℝ) : ℝ := readout A (fun i => logit q (keys i)) value

theorem mass_pos (A : Finset I) (h : A.Nonempty) (z : I → ℝ) : 0 < mass A z := by
  exact Finset.sum_pos (fun i _ => Real.exp_pos (z i)) h

theorem weights_sum_one (A : Finset I) (h : A.Nonempty) (z : I → ℝ) :
    ∑ i ∈ A, weight A z i = 1 := by
  simp only [weight, ← Finset.sum_div]
  exact div_self (mass_pos A h z).ne'

theorem readout_le (A : Finset I) (h : A.Nonempty) (z v : I → ℝ)
    (U : ℝ) (bounded : ∀ i ∈ A, v i ≤ U) : readout A z v ≤ U := by
  calc
    readout A z v ≤ ∑ i ∈ A, weight A z i * U := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (bounded i hi) (div_nonneg (Real.exp_pos _).le (mass_pos A h z).le)
    _ = (∑ i ∈ A, weight A z i) * U := (Finset.sum_mul A (weight A z) U).symm
    _ = U := by rw [weights_sum_one A h, one_mul]

/-- Both the numerator and the normalizer depend only on visible positions. -/
theorem readout_congr (A : Finset I) (z z' v v' : I → ℝ)
    (hz : ∀ i ∈ A, z i = z' i) (hv : ∀ i ∈ A, v i = v' i) :
    readout A z v = readout A z' v' := by
  have hm : mass A z = mass A z' := Finset.sum_congr rfl (fun i hi => congrArg Real.exp (hz i hi))
  apply Finset.sum_congr rfl
  intro i hi
  simp only [weight, hz i hi, hm, hv i hi]

end Attention
