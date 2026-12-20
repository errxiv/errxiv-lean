import Mathlib.Data.Real.Basic

namespace SimPO

theorem logit_common_baseline (β γ c Sw Sl : ℝ) (lw ll : ℕ) (hw : lw ≠ 0) (hl : ll ≠ 0) :
    let w := β * Sw / (lw : ℝ)
    let l := β * Sl / (ll : ℝ)
    (w + c) - (l + c) - γ = w - l - γ := by
  simp only [add_sub_add_right_eq_sub]
