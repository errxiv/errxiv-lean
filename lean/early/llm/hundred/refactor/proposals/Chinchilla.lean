import ComputeLaw
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

-- Chinchilla (Hoffmann et al. 2022): iso-FLOP allocation.
namespace ChinchillaP013

noncomputable def proxyFLOPs (N D : ℝ) : ℝ := ComputeLaw.proxy N D

theorem isoFLOP_trade (N D k : ℝ) (hk : k ≠ 0) :
    proxyFLOPs (k * N) (D / k) = proxyFLOPs N D := by
  unfold proxyFLOPs ComputeLaw.proxy
  field_simp [hk]
  ring

end ChinchillaP013
