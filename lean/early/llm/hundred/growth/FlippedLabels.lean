/- Source: "Larger language models do in-context learning differently" (P026), PDF p.4,
   Section 3 and Figure 2 caption: evaluation ground-truth labels are not flipped, so a
   model that perfectly flips its binary predictions turns every hit into a miss and
   vice versa.  Scope: that complementarity in aggregate, for a list whose entries record
   per-sample correctness (true = correct).  Core Nat/Bool only, no imports. -/

namespace FlippedLabels

/-- Number of correct predictions in a list of per-sample correctness evidence. -/
def correctCount : List Bool → Nat
  | [] => 0
  | true :: rest => correctCount rest + 1
  | false :: rest => correctCount rest

/-- Correct counts before and after flipping every binary prediction add up to the
    number of evaluation samples. -/
theorem correctCount_add_map_not (xs : List Bool) :
    correctCount xs + correctCount (xs.map Bool.not) = xs.length := by
  induction xs with
  | nil => rfl
  | cons b rest ih =>
      cases b
      · simp only [List.map_cons, Bool.not_false, List.length_cons]
        simp only [correctCount]
        omega
      · simp only [List.map_cons, Bool.not_true, List.length_cons]
        simp only [correctCount]
        omega

end FlippedLabels
