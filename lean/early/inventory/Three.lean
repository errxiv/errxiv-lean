import PaperCore
open Finset
example {n : ℕ} {X : Type*} (bos : X) (x : Fin n → X) (i : Fin n) :
    Attention.shiftRight bos x i =
      (if 0 < i.val then x ⟨i.val-1, by have := i.isLt; omega⟩ else bos) := by rfl
example (N D : ℝ) : ChinchillaP013.proxyFLOPs N D = 6 * N * D := by rfl
example (V : Finset Nat) (forward backward : Nat → ℝ) :
    MiddleAgreement.totalVariationOnVocab V forward backward =
      (∑ z ∈ V, |forward z - backward z|) / 2 := by rfl
