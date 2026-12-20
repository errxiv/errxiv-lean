import Mathlib.Tactic.NormNum

/- Source: Flan mixture ablation (P149), PDF p.8, Table 2, rows All (Equal), All - CoT and
   All (Weighted), columns CoT and MMLU.  Values are integers in tenths of a point
   (41.4 -> 414).  Scope: the drop caused by leaving out the CoT mixture on both metrics,
   and the fact that reweighting helps MMLU but not CoT. -/

namespace FlanMixture

/-- All (Equal), CoT column: 41.4. -/
def allEqualCoT : ℕ := 414

/-- All (Equal), MMLU column: 47.3. -/
def allEqualMMLU : ℕ := 473

/-- All - CoT, CoT column: 29.1. -/
def minusCoTCoT : ℕ := 291

/-- All - CoT, MMLU column: 46.8. -/
def minusCoTMMLU : ℕ := 468

/-- All (Weighted), CoT column: 40.1. -/
def weightedCoT : ℕ := 401

/-- All (Weighted), MMLU column: 48.1. -/
def weightedMMLU : ℕ := 481

/-- Removing the CoT mixture costs 123 tenths on CoT but only 5 on MMLU; the weighted
    mixture gains 8 tenths on MMLU yet loses 13 tenths on CoT versus equal weights. -/
theorem cot_ablation_and_weighting :
    allEqualCoT - minusCoTCoT = 123
      ∧ allEqualMMLU - minusCoTMMLU = 5
      ∧ weightedMMLU - allEqualMMLU = 8
      ∧ allEqualCoT - weightedCoT = 13 := by
  norm_num [allEqualCoT, allEqualMMLU, minusCoTCoT, minusCoTMMLU,
    weightedCoT, weightedMMLU]

end FlanMixture
