import FlashBounds
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Block-Max WAND (P018), PDF p.5, Section 5.2 / Algorithm 1: the `CheckBlockMax(θ, p)` test
and the branch in which it returns `false`, so the candidate is skipped.

Boundary: one candidate document `d` lying in one block of an aligned (equi-)partition,
over the exact reals.  Contributions are `weight t * impact t` with nonnegative weights;
`blockBound` lifts the stored per-term block maxima to a score upper bound, and
`thresholdSafe` converts `k` witnesses at level `θ` plus a strict cutoff into exclusion
from the top-k.  Only membership `d ∈ block` is used, so the argument is independent of
where the block boundaries were placed.  Nothing about pointer movement or running time.
-/

namespace BlockMaxP018

open FlashRetrieve

variable {Doc Term : Type*}

/-- Algorithm 1 with `flag == false`: the candidate's per-term impacts are dominated by the
block maxima, the resulting bound is strictly below `θ`, and `k` witnesses already reach
`θ`; hence the candidate cannot enter the top-k. -/
theorem checkBlockMax_fail_skips (docs witnesses block : Finset Doc) (score : Doc → ℝ)
    (terms : Finset Term) (weight impact bound : Term → ℝ) (k : ℕ) (θ : ℝ) (d : Doc)
    (hw : ∀ t ∈ terms, 0 ≤ weight t) (hm : ∀ t ∈ terms, impact t ≤ bound t)
    (hd : d ∈ block)
    (hscore : score d ≤ ∑ t ∈ terms, weight t * impact t)
    (cut : (∑ t ∈ terms, weight t * bound t) < θ)
    (hs : witnesses ⊆ docs) (hc : k ≤ witnesses.card)
    (hwit : ∀ w ∈ witnesses, θ ≤ score w) :
    ¬ eligible docs score k d :=
  thresholdSafe docs witnesses score k θ hs hc hwit d
    (lt_of_le_of_lt (le_trans hscore (blockBound terms weight impact bound hw hm)) cut)

end BlockMaxP018
