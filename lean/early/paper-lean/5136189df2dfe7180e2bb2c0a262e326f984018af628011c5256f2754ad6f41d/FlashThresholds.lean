import FlashBounds

namespace FlashRetrieve

variable {Doc Term : Type*}

/-- A stale, lower publication threshold may retain extra records. -/
theorem staleRetains {old current value : ℝ} (h : old ≤ current) (kept : current ≤ value) :
    old ≤ value := h.trans kept

/-- A globally eligible record remains eligible in its own local shard. -/
theorem localEligible (docs shard : Finset Doc) (score : Doc → ℝ) (k : ℕ) (d : Doc)
    (hs : shard ⊆ docs) (hd : d ∈ shard) (hg : eligible docs score k d) :
    eligible shard score k d := by
  refine ⟨hd, lt_of_le_of_lt (Finset.card_le_card ?_) hg.2⟩
  intro x hx
  obtain ⟨hx', hbetter⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hs hx', hbetter⟩

/-- §3.2. Compose lower bin edge, recorded kth score, and collection kth score. -/
theorem histogramSafe {edge recorded kth : ℝ} (hbin : edge ≤ recorded)
    (hsubset : recorded ≤ kth) : edge ≤ kth := hbin.trans hsubset

/-- An atomic max of safe values preserves the threshold invariant. -/
theorem raiseSafe {old estimate kth : ℝ} (ho : old ≤ kth) (he : estimate ≤ kth) :
    max old estimate ≤ kth := max_le ho he

end FlashRetrieve
