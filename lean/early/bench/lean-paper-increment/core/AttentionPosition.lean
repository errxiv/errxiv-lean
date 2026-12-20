import AttentionWeights

-- AttentionPosition.lean
noncomputable section
namespace Attention

variable {I : Type*}

/-- Positional encoding for one frequency and the fixed linear mixing of its two coordinates. -/
def pe (ω p : ℝ) := (Real.sin (ω*p), Real.cos (ω*p))
def shiftPE (ω k : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun x := (x.1 * Real.cos (ω*k) + x.2 * Real.sin (ω*k),
              x.2 * Real.cos (ω*k) - x.1 * Real.sin (ω*k))
  map_add' a b := by apply Prod.ext <;> dsimp <;> ring
  map_smul' a b := by apply Prod.ext <;> dsimp <;> ring

theorem pe_shift (ω p k : ℝ) : pe ω (p+k) = shiftPE ω k (pe ω p) := by
  apply Prod.ext <;> simp [pe, shiftPE, mul_add, Real.sin_add, Real.cos_add]

end Attention
end
