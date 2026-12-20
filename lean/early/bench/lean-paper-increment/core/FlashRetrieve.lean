import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic

-- FlashBounds.lean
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
  have hsub : witnesses ⊆ docs.filter (fun x => score d < score x) := fun x hx =>
    Finset.mem_filter.mpr ⟨hs hx, hd.trans_le (hw x hx)⟩
  exact absurd h.2 (Nat.not_lt_of_ge (hc.trans (Finset.card_le_card hsub)))

/-- Eq. (5). Combines bounded block scores, a strict cutoff, and the safe threshold. -/
theorem skipBlock (docs block witnesses : Finset Doc) (score : Doc → ℝ) (k : ℕ)
    (upper θ : ℝ) (hs : witnesses ⊆ docs) (hc : k ≤ witnesses.card)
    (hw : ∀ w ∈ witnesses, θ ≤ score w) (hb : ∀ d ∈ block, score d ≤ upper)
    (cut : upper < θ) : ∀ d ∈ block, ¬ eligible docs score k d := by
  intro d hd
  exact thresholdSafe docs witnesses score k θ hs hc hw d (lt_of_le_of_lt (hb d hd) cut)



-- FlashCosts.lean


variable {Doc Term : Type*}

/-- §3.1 payload comparisons, excluding metadata. -/
theorem denseSmaller (positions postings : ℕ) :
    2 * positions < 4 * postings ↔ positions < 2 * postings := by omega

theorem quantizedSmaller (positions postings : ℕ) :
    positions < 4 * postings ↔ positions / 4 < postings := by omega

/-- Arithmetic comparison conditional on the measurements reported in Table 2. -/
theorem table2_bm25 (baseline engine : ℕ) (hb : baseline = 560) (he : engine = 39) :
    14 * engine ≤ baseline ∧ baseline < 15 * engine := by omega



-- FlashThresholds.lean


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
  exact Finset.mem_filter.mpr ⟨hs (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩

/-- §3.2. Compose lower bin edge, recorded kth score, and collection kth score. -/
theorem histogramSafe {edge recorded kth : ℝ} (hbin : edge ≤ recorded)
    (hsubset : recorded ≤ kth) : edge ≤ kth := hbin.trans hsubset

/-- An atomic max of safe values preserves the threshold invariant. -/
theorem raiseSafe {old estimate kth : ℝ} (ho : old ≤ kth) (he : estimate ≤ kth) :
    max old estimate ≤ kth := max_le ho he

end FlashRetrieve

-- BlockMax.lean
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

-- FlashRetrieve.lean
/-! # 跳过整块，为什么还能保住前 k 个结果？
把索引上界、查询权重和已有候选串在一起，即可推出安全剪枝。
这里使用精确分数；GPU 延迟与吞吐由实验检验。 -/

namespace FlashRetrieve

variable {Doc Term : Type*}

/-- 已有 k 个达标候选，且块上界严格低于门槛，即可跳过整块。 -/
theorem skipFromPostings (docs block witnesses : Finset Doc) (terms : Finset Term)
    (weight bound : Term → ℝ) (impact : Doc → Term → ℝ) (k : ℕ) (θ : ℝ)
    (hw : ∀ t ∈ terms, 0 ≤ weight t)
    (hm : ∀ d ∈ block, ∀ t ∈ terms, impact d t ≤ bound t)
    (hs : witnesses ⊆ docs) (hc : k ≤ witnesses.card)
    (hscores : ∀ d ∈ witnesses, θ ≤ ∑ t ∈ terms, weight t * impact d t)
    (cut : (∑ t ∈ terms, weight t * bound t) < θ) :
    ∀ d ∈ block, ¬ eligible docs (fun d => ∑ t ∈ terms, weight t * impact d t) k d := by
  intro d inBlock
  -- 把每一项的安全上界加起来，得到这个文档的总分上界。
  have bounded := blockBound terms weight (impact d) bound hw (hm d inBlock)
  -- 整块的上界严格低于门槛，因此这个文档也达不到门槛。
  have below := lt_of_le_of_lt bounded cut
  -- 已有至少 k 个文档达到门槛，这个文档便无法进入前 k。
  exact thresholdSafe docs witnesses _ k θ hs hc hscores d below

end FlashRetrieve
