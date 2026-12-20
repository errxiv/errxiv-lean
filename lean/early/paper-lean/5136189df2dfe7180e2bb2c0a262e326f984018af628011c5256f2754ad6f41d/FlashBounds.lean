import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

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

end FlashRetrieve
