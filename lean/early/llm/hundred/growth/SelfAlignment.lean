import Mathlib.Data.Finset.Card

/- Source: SELF-ALIGN / Dromedary (P196), PDF p.2, Figure 1 and the accompanying text on
   the seed prompt pool: "195 seed prompts", made of "175 seed prompts ... plus 20
   topic-specific prompts".  Scope: only this seed pool.  The general seeds and the
   topic-specific seeds are disjoint index sets of sizes 175 and 20, so the pool has
   exactly 195 prompts; no other supervision quantity is involved. -/

namespace SelfAlignment

/-- The disjoint general and topic-specific seed blocks give a 195-prompt seed pool. -/
theorem seedPool_size (general topic : Finset Nat)
    (h : Disjoint general topic) (hg : general.card = 175) (ht : topic.card = 20) :
    (general ∪ topic).card = 195 := by
  simpa [Finset.card_union_of_disjoint h, hg, ht]

end SelfAlignment
