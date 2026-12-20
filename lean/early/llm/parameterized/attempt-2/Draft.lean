/-- Value `1` gives the denominator: the plain softmax normalizer is the same reduction. -/
lemma normalizer_eq_weightedExp (A : Finset ℕ) (s : ℕ → ℝ) (m : ℝ) :
    Finset.sum A (fun i => Real.exp (s i - m)) = weightedExp A s (fun _ => 1) m := by
  simp only [weightedExp_apply, one_mul]

/-- Block re-referencing: moving a whole block from reference score `m` to reference score `m'`
is exactly multiplication by `exp (m - m')`. No order hypothesis on `m`, `m'` is needed. -/
lemma weightedExp_rescale (A : Finset ℕ) (s v : ℕ → ℝ) (m m' : ℝ) :
    weightedExp A s v m * Real.exp (m - m') = weightedExp A s v m' := by
  simp only [weightedExp_apply, Finset.sum_mul, mul_assoc, exp_rescale]

/-- Merging two disjoint blocks that already share the reference score. -/
lemma weightedExp_union (A B : Finset ℕ) (hAB : Disjoint A B) (s v : ℕ → ℝ) (m : ℝ) :
    weightedExp A s v m + weightedExp B s v m = weightedExp (A ∪ B) s v m := by
  simp only [weightedExp_apply]
  exact (Finset.sum_union hAB).symm

/-- **Rescale-then-merge**, the general block law: two disjoint blocks kept at their own reference
scores `m₁`, `m₂` are moved to a common reference `m'` and added. The online update, the
Rabe–Staats numerator merge and the FlashAttention row merge are all instances of this lemma. -/
lemma weightedExp_two_block (A B : Finset ℕ) (hAB : Disjoint A B) (s v : ℕ → ℝ)
    (m₁ m₂ m' : ℝ) :
    weightedExp A s v m₁ * Real.exp (m₁ - m') + weightedExp B s v m₂ * Real.exp (m₂ - m')
      = weightedExp (A ∪ B) s v m' := by
  rw [weightedExp_rescale A s v m₁ m', weightedExp_rescale B s v m₂ m',
    weightedExp_union A B hAB s v m']

/-- The instance the algorithms use: the common reference score is `max m₁ m₂`. -/
lemma weightedExp_two_block_max (A B : Finset ℕ) (hAB : Disjoint A B) (s v : ℕ → ℝ)
    (m₁ m₂ : ℝ) :
    weightedExp A s v m₁ * Real.exp (m₁ - max m₁ m₂)
        + weightedExp B s v m₂ * Real.exp (m₂ - max m₁ m₂)
      = weightedExp (A ∪ B) s v (max m₁ m₂) :=
  weightedExp_two_block A B hAB s v m₁ m₂ (max m₁ m₂)

/-- Appending one index to a `range` block at a fixed reference score. -/
lemma weightedExp_range_succ (s v : ℕ → ℝ) (n : ℕ) (m : ℝ) :
    weightedExp (Finset.range (n + 1)) s v m
      = weightedExp (Finset.range n) s v m + v n * Real.exp (s n - m) := by
  simp only [weightedExp_apply]
  exact Finset.sum_range_succ _ n

/-- One online step for an arbitrary value coordinate: re-reference the consumed block to the new
maximum `max m (s n)` (the same law as in `weightedExp_two_block`) and append the new summand,
i.e. the second block is the single new index. With `v ≡ 1` this is the normalizer update, with
`v` a value coordinate it is the numerator update. -/
lemma weightedExp_online_step (s v : ℕ → ℝ) (n : ℕ) (m : ℝ) :
    weightedExp (Finset.range n) s v m * Real.exp (m - max m (s n))
        + v n * Real.exp (s n - max m (s n))
      = weightedExp (Finset.range (n + 1)) s v (max m (s n)) := by
  rw [weightedExp_rescale (Finset.range n) s v m (max m (s n)),
    weightedExp_range_succ s v n (max m (s n))]

/-- One step of Algorithm 3, line 5 (p. 3), over the exact reals: if `d` is the normalizer
of the first `n` entries relative to `m`, then rescaling `d` to `max m (x n)` and adding the
new term gives the normalizer of the first `n+1` entries relative to `max m (x n)`. -/
theorem online_normalizer_rescale (x : ℕ → ℝ) (n : ℕ) (m d : ℝ)
    (hd : d = Finset.sum (Finset.range n) (fun j => Real.exp (x j - m))) :
    d * Real.exp (m - max m (x n)) + Real.exp (x n - max m (x n))
      = Finset.sum (Finset.range (n + 1)) (fun j => Real.exp (x j - max m (x n))) := by
  -- The normalizers are the weighted reduction at value `1`; then apply the generic online step.
  rw [hd, normalizer_eq_weightedExp (Finset.range n) x m,
    normalizer_eq_weightedExp (Finset.range (n + 1)) x (max m (x n))]
  simpa only [one_mul] using weightedExp_online_step x (fun _ => (1 : ℝ)) n m

end OnlineSoftmax
end P004
