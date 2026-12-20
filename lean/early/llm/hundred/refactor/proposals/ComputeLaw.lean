/- Shared training-compute proxy C ≈ 6ND (PaLM; Chinchilla).
Only `OfNat R 6` and `Mul R` are required, so unfolding `proxy` at ℝ or ℚ yields
literally the original `6 * N * D` with that type's own numeral instance. -/
namespace ComputeLaw

def proxy {R : Type*} [OfNat R 6] [Mul R] (N D : R) : R := 6 * N * D

end ComputeLaw
