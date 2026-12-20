import PaperTables

/-! Isomorphic table relations, semantic names only (no Δ or other symbols).

`int_sub_relation a b d` abbreviates the proposition `(a : Int) - b = d`.
`int_sub_relation_pair a b d a c e` abbreviates the conjunction of two such
differences sharing the baseline `a`. Both are plain reducible abbreviations,
so `table_fact` still checks a closed decidable proposition by `decide`. -/

abbrev int_sub_relation (a b d : Int) : Prop := a - b = d

abbrev int_sub_relation_pair (a b d c e : Int) : Prop :=
  int_sub_relation a b d ∧ int_sub_relation a c e

-- Self-Planning (Jiang et al. 2024): pass@10 gains over Direct and CodeCoT.
namespace SelfPlanning

table_fact selfPlanningPassAt10GainOverDirectAndCodeCoT :
    int_sub_relation_pair 763 750 13 686 77

end SelfPlanning
