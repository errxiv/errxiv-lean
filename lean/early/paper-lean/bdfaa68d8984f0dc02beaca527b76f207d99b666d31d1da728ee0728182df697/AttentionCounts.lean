import AttentionWeights

noncomputable section
namespace Attention

variable {I : Type*}

/-- Fixed-width heads preserve the leading dot-product count under a partition of the width. -/
theorem head_dot_count (n h dHead dModel : ℕ) (width : h * dHead = dModel) :
    h * (n*n*dHead) = n*n*dModel := by rw [← width]; ring

/-- Comparison of the leading monomials in Table 1 (attention mixing vs recurrence). -/
theorem mixing_count_lt {n d : ℕ} (hn : 0 < n) (hd : n < d) :
    n*n*d < n*d*d := by
  exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hd hn) (hn.trans hd)
/-- Table 2, EN-DE newstest2014: arithmetic conditional on the displayed scores. -/
theorem reported_bleu_delta (big ensemble : ℚ) (hb : big = 28.4) (he : ensemble = 26.36) :
    big - ensemble = 2.04 := by rw [hb, he]; norm_num

end Attention
