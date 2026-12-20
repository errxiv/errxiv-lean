import Mathlib.Tactic.NormNum

/- Source: MultiEval (P438), PDF p.3, Table 1, the four Machine Translation rows:
   FLoRes-200 HRL/LRL under XXX->Eng and Eng->XXX, metric ChrF++, column ChatGPT.
   Values are kept as integers in hundredths of a point (58.64 -> 5864).
   Scope: the two within-direction resource gaps and their comparison; nothing about
   the reference columns or about sampling error. -/

namespace MultiEval

/-- ChatGPT ChrF++ on FLoRes-200 HRL, direction XXX->Eng: 58.64. -/
def xxxEngHRL : ℕ := 5864

/-- ChatGPT ChrF++ on FLoRes-200 LRL, direction XXX->Eng: 27.75. -/
def xxxEngLRL : ℕ := 2775

/-- ChatGPT ChrF++ on FLoRes-200 HRL, direction Eng->XXX: 51.12. -/
def engXxxHRL : ℕ := 5112

/-- ChatGPT ChrF++ on FLoRes-200 LRL, direction Eng->XXX: 21.57. -/
def engXxxLRL : ℕ := 2157

/-- The HRL-minus-LRL gap is 3089 hundredths for XXX->Eng and 2955 for Eng->XXX,
    and the first gap exceeds the second by 134 hundredths. -/
theorem flores_resource_gaps :
    xxxEngHRL - xxxEngLRL = 3089
      ∧ engXxxHRL - engXxxLRL = 2955
      ∧ (xxxEngHRL - xxxEngLRL) - (engXxxHRL - engXxxLRL) = 134 := by
  norm_num [xxxEngHRL, xxxEngLRL, engXxxHRL, engXxxLRL]

end MultiEval
