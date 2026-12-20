import FlashBounds

namespace FlashRetrieve

variable {Doc Term : Type*}

/-- §3.1 payload comparisons, excluding metadata. -/
theorem denseSmaller (positions postings : ℕ) :
    2 * positions < 4 * postings ↔ positions < 2 * postings := by omega

theorem quantizedSmaller (positions postings : ℕ) :
    positions < 4 * postings ↔ positions / 4 < postings := by omega

/-- Arithmetic comparison conditional on the measurements reported in Table 2. -/
theorem table2_bm25 (baseline engine : ℕ) (hb : baseline = 560) (he : engine = 39) :
    14 * engine ≤ baseline ∧ baseline < 15 * engine := by omega

end FlashRetrieve
