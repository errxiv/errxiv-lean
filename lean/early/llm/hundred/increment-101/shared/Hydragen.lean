import AttentionWeights
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Hydragen

open Attention

/-- Hydragen (arXiv 2402.05099v2) §3.1, eqs. (4)–(5): one fixed query, one output coordinate.
The readout over two disjoint nonempty blocks is the LSE-weighted mean of the block readouts. -/
theorem hydragen_prefixSuffix (A B : Finset ℕ) (h : Disjoint A B)
    (ha : A.Nonempty) (hb : B.Nonempty) (z v : ℕ → ℝ) :
    readout (A ∪ B) z v =
      (readout A z v * Real.exp (Real.log (mass A z)) +
          readout B z v * Real.exp (Real.log (mass B z))) /
        (Real.exp (Real.log (mass A z)) + Real.exp (Real.log (mass B z))) := by
  have hA : 0 < mass A z := mass_pos A ha z
  have hB : 0 < mass B z := mass_pos B hb z
  rw [Real.exp_log hA, Real.exp_log hB]
  have hunion : mass (A ∪ B) z = mass A z + mass B z := by
    simp only [mass, Finset.sum_union h]
  have hread : ∀ T : Finset ℕ, readout T z v = (∑ i ∈ T, Real.exp (z i) * v i) / mass T z := by
    intro T
    simp only [readout, weight, div_mul_eq_mul_div, Finset.sum_div]
  rw [hread (A ∪ B), hread A, hread B, hunion]
  field_simp
  rw [Finset.sum_union h]

end Hydragen
