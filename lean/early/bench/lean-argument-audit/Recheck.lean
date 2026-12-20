import Claims

namespace Audit

-- Table 1, p.152. One unit = 0.01 g. Each row = actual, BP, tree, XGBoost.
abbrev Row := Nat × Nat × Nat × Nat
def rice : List Row := [
  (86000, 71784, 97640, 89525),
  (102420, 81151, 116900, 116733),
  (11730, 25413, 12910, 11845),
  (31410, 39317, 35550, 31900),
  (51880, 53221, 58870, 53656),
  (71500, 67125, 81100, 73457),
  (90290, 80576, 102650, 94320),
  (107990, 89943, 123230, 123310),
  (11900, 28406, 13130, 12009),
  (32180, 46202, 36180, 32363),
  (53160, 60106, 60260, 55220),
  (73140, 74010, 82840, 74743),
  (92120, 87914, 104620, 96298),
  (110400, 98735, 125860, 125846)]

def bp : Sample := rice.map fun r => (r.1,r.2.1)
def tree : Sample := rice.map fun r => (r.1,r.2.2.1)
def xgb : Sample := rice.map fun r => (r.1,r.2.2.2)

-- Nearest hundredth of R², lower midpoint inclusive, upper exclusive.
abbrev roundedR2 (s : Sample) (q : Int) :=
  total s > 0 ∧ (2*q-1)*total s ≤ 200*(total s-residual s) ∧
    200*(total s-residual s) < (2*q+1)*total s

-- Eq. 13 only specifies a single row. Try the equal-weight mean explicitly.
-- Accumulate the sum of exact fractions by cross multiplication.
def relSum (s : Sample) : Nat × Nat := s.foldl (fun acc p =>
  (acc.1*p.1 + ((p.1 : Int) - p.2).natAbs*acc.2, acc.2*p.1)) (0,1)

abbrev roundedMAPE (s : Sample) (q : Nat) :=
  let n := (relSum s).1
  let d := (relSum s).2 * s.length
  0 < d ∧ 2*q*d ≤ 200*n+d ∧ 200*n < (2*q+1)*d

table_fact riceR2 : roundedR2 bp 87 ∧ roundedR2 tree 91 ∧ roundedR2 xgb 95
table_fact riceMean :
  roundedMAPE bp 30 ∧ roundedMAPE tree 13 ∧ roundedMAPE xgb 5
table_fact riceGap : ¬ roundedMAPE bp 18 ∧ ¬ roundedMAPE tree 11

-- Ranking is independently checkable even if the absolute values differ.
abbrev below (a b : Sample) :=
  (relSum a).1 * (relSum b).2 * b.length < (relSum b).1 * (relSum a).2 * a.length
table_fact ranking :
  total xgb = total tree ∧ total tree = total bp ∧
  residual xgb < residual tree ∧ residual tree < residual bp ∧
  below xgb tree ∧ below tree bp
end Audit
