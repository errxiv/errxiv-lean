import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace HydragenIndependent

noncomputable def mass (T : Finset ℕ) (z : ℕ → ℝ) : ℝ :=
  ∑ i ∈ T, Real.exp (z i)

noncomputable def readout (T : Finset ℕ) (z v : ℕ → ℝ) : ℝ :=
  ∑ i ∈ T, (Real.exp (z i) / mass T z) * v i

theorem attention_prefixSuffix (A B : Finset ℕ) (h : Disjoint A B)
    (ha : A.Nonempty) (hb : B.Nonempty) (z v : ℕ → ℝ) :
    readout (A ∪ B) z v
      = (readout A z v * Real.exp (Real.log (mass A z))
          + readout B z v * Real.exp (Real.log (mass B z)))
        / (Real.exp (Real.log (mass A z)) + Real.exp (Real.log (mass B z))) := by
  have hpos : ∀ T : Finset ℕ, T.Nonempty → 0 < mass T z := fun T hT =>
    Finset.sum_pos (fun i _ => Real.exp_pos (z i)) hT
  have hA : 0 < mass A z := hpos A ha
  have hB : 0 < mass B z := hpos B hb
  have hAB : 0 < mass (A ∪ B) z := by
    obtain ⟨a, haA⟩ := ha
    exact hpos (A ∪ B) ⟨a, Finset.mem_union_left B haA⟩
  have hsum : mass (A ∪ B) z = mass A z + mass B z := Finset.sum_union h
  have key : ∀ T : Finset ℕ, mass T z ≠ 0 → readout T z v * mass T z
      = ∑ i ∈ T, Real.exp (z i) * v i := by
    intro T hT
    simp only [readout, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    field_simp
  rw [Real.exp_log hA, Real.exp_log hB,
    eq_div_iff (ne_of_gt (add_pos hA hB)), ← hsum,
    key (A ∪ B) (ne_of_gt hAB), key A (ne_of_gt hA), key B (ne_of_gt hB),
    Finset.sum_union h]

end HydragenIndependent
