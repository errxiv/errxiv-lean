import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/- Ideal exact scores. A cutoff tie is eligible; no ID ordering is assumed. -/
namespace FlashRetrieve

variable {Doc Term : Type*}

def eligible (docs : Finset Doc) (score : Doc → ℝ) (k : ℕ) (d : Doc) : Prop :=
  d ∈ docs ∧ (docs.filter fun x => score d < score x).card < k

/-- Eq. (1), (3), (4). Per-term conservative maxima induce a score upper bound. -/
theorem blockBound (terms : Finset Term) (weight impact bound : Term → ℝ)
    (hw : ∀ t ∈ terms, 0 ≤ weight t) (hm : ∀ t ∈ terms, impact t ≤ bound t) :
    (∑ t ∈ terms, weight t * impact t) ≤ ∑ t ∈ terms, weight t * bound t := by
  exact Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hm t ht) (hw t ht)

/-- k different records reaching threshold θ certify that any score below θ loses. -/
theorem thresholdSafe (docs witnesses : Finset Doc) (score : Doc → ℝ) (k : ℕ)
    (θ : ℝ) (hs : witnesses ⊆ docs) (hc : k ≤ witnesses.card)
    (hw : ∀ w ∈ witnesses, θ ≤ score w) (d : Doc) (hd : score d < θ) :
    ¬ eligible docs score k d := by
  intro h
  have hsub : witnesses ⊆ docs.filter (fun x => score d < score x) := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨hs hx, lt_of_lt_of_le hd (hw x hx)⟩
  exact (Nat.not_lt_of_ge (hc.trans (Finset.card_le_card hsub))) h.2

/-- Eq. (5). Combines bounded block scores, a strict cutoff, and the safe threshold. -/
theorem skipBlock (docs block witnesses : Finset Doc) (score : Doc → ℝ) (k : ℕ)
    (upper θ : ℝ) (hs : witnesses ⊆ docs) (hc : k ≤ witnesses.card)
    (hw : ∀ w ∈ witnesses, θ ≤ score w) (hb : ∀ d ∈ block, score d ≤ upper)
    (cut : upper < θ) : ∀ d ∈ block, ¬ eligible docs score k d := by
  intro d hd
  exact thresholdSafe docs witnesses score k θ hs hc hw d (lt_of_le_of_lt (hb d hd) cut)

/-- End-to-end mathematical implication for one block, given certified witnesses. -/
theorem skipFromPostings (docs block witnesses : Finset Doc) (terms : Finset Term)
    (weight bound : Term → ℝ) (impact : Doc → Term → ℝ) (k : ℕ) (θ : ℝ)
    (hw : ∀ t ∈ terms, 0 ≤ weight t)
    (hm : ∀ d ∈ block, ∀ t ∈ terms, impact d t ≤ bound t)
    (hs : witnesses ⊆ docs) (hc : k ≤ witnesses.card)
    (hscores : ∀ d ∈ witnesses, θ ≤ ∑ t ∈ terms, weight t * impact d t)
    (cut : (∑ t ∈ terms, weight t * bound t) < θ) :
    ∀ d ∈ block, ¬ eligible docs (fun d => ∑ t ∈ terms, weight t * impact d t) k d := by
  apply skipBlock docs block witnesses _ k _ θ hs hc hscores _ cut
  intro d hd
  exact blockBound terms weight (impact d) bound hw (hm d hd)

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

/-- §3.1 payload comparisons, excluding metadata. -/
theorem denseSmaller (positions postings : ℕ) :
    2 * positions < 4 * postings ↔ positions < 2 * postings := by omega

theorem quantizedSmaller (positions postings : ℕ) :
    positions < 4 * postings ↔ positions / 4 < postings := by omega

/-- Arithmetic comparison conditional on the measurements reported in Table 2. -/
theorem table2_bm25 (baseline engine : ℕ) (hb : baseline = 560) (he : engine = 39) :
    14 * engine ≤ baseline ∧ baseline < 15 * engine := by omega

end FlashRetrieve
