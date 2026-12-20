import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Preferences

/- Source: preference-modeling report (P157), PDF p.14-15, Section 3.1, Eq. (3.1):
   L_PM = log(1 + e^(r_bad - r_good)), where the value head scores completions of one
   prompt.  Scope: invariance of this real pairwise loss under adding a common
   prompt-level baseline to both scores.  The cancellation of the baseline in the score
   difference is exactly the project lemma Preferences.dpo_common_baseline. -/

namespace PairPreference

/-- The per-pair preference loss of Eq. (3.1). -/
noncomputable def prefLoss (rGood rBad : ℝ) : ℝ :=
  Real.log (1 + Real.exp (rBad - rGood))

/-- Adding the same prompt-level baseline to both scores leaves the loss unchanged:
    the baseline cancels in r_bad - r_good inside log(1 + exp(-)). -/
theorem prefLoss_common_baseline_invariant (rGood rBad b : ℝ) :
    prefLoss (rGood + b) (rBad + b) = prefLoss rGood rBad := by
  simp only [prefLoss, dpo_common_baseline rBad rGood b]

end PairPreference
