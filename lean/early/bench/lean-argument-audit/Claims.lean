import PaperTables

/- Matched observations and stronger claims. Each negative result is a proof
   of a negation or a counterexample, never a failed proof search. -/
namespace Audit

-- P1. Equal mass on three rows. Use centered columns, no rounding.
abbrev Rows := List (Int × Int)
def col (s : Rows) (f : Int × Int → Int) := (s.map f).sum
abbrev centered (s : Rows) := col s Prod.fst = 0 ∧ col s Prod.snd = 0
def dot (s : Rows) := col s (fun p => p.1 * p.2)
def freq (s : Rows) (f : Int × Int → Bool) := (s.filter f).length
abbrev factors (s : Rows) (a b : Int) :=
  s.length * freq s (fun p => p.1 == a && p.2 == b) =
    freq s (fun p => p.1 == a) * freq s (fun p => p.2 == b)

def cloud : Rows := [(-1,1), (0,-2), (1,1)]
-- Realize the example as PCA scores: input columns x+y and x-y
-- have the same norm. Their centered Gram matrix is [[8,-4],[-4,8]].
def raw : Rows := cloud.map fun p => (p.1 + p.2, p.1 - p.2)
def gramAction (a b : Int) : Int × Int :=
  (col raw (fun p => p.1 * (a*p.1 + b*p.2)),
   col raw (fun p => p.2 * (a*p.1 + b*p.2)))

table_fact principalAxes :
  centered raw ∧ gramAction 1 1 = (4,4) ∧ gramAction 1 (-1) = (12,-12) ∧
  raw.map (fun p => (p.1+p.2,p.1-p.2)) = cloud.map (fun p => (2*p.1,2*p.2))

table_fact uncorrelated : centered cloud ∧ dot cloud = 0
table_fact dependent : ¬ factors cloud 0 (-2)

theorem covarianceGap :
    ¬ (∀ s : Rows, centered s → dot s = 0 → ∀ a b, factors s a b) := by
  intro h
  exact dependent (h cloud uncorrelated.1 uncorrelated.2 0 (-2))

-- P2. Table 2, 3x3 principal submatrix in units of 1/100000.
-- Vary only entry (1,2) and its transpose. A covariance must give
-- nonnegative variance in EVERY direction, including (10000,-10000,-3).
def varianceProbe (r : Int) : Int :=
  let a : Int := 10000
  let b : Int := -10000
  let c : Int := -3
  100000*(a*a+b*b+c*c) + 2*(r*a*b + 21780*a*c + 21750*b*c)

def det3 (r : Int) : Int :=
  let u : Int := 100000
  let x : Int := 21780
  let y : Int := 21750
  u^3 + 2*r*x*y - u*(r*r+x*x+y*y)

table_fact printedNotPSD : varianceProbe 100000 = -900000 ∧ det3 100000 = -90000000
table_fact roundedProbe :
  99995 < (99999 : Int) ∧ (99999 : Int) < 100000 ∧ varianceProbe 99999 > 0 ∧
  (100000 : Int)^2 - 99999^2 > 0 ∧ det3 99999 = 18962470000
table_fact cumulative : 654004 + 270663 + 34482 = 959149

-- K1. Ordinary votes before any deterministic tie-break.
abbrev uniqueTop (a b c : Nat) : Prop :=
  (a > b ∧ a > c) ∨ (b > a ∧ b > c) ∨ (c > a ∧ c > b)
table_fact figureVote : 3 + 2 = 5 ∧ 3 > 2

theorem binaryOdd (a b : Nat) (odd : (a+b)%2 = 1) : a ≠ b := by omega

theorem multiclassGap :
    ¬ (∀ a b c : Nat, (a+b+c)%2 = 1 → uniqueTop a b c) := by
  intro h
  have tie := h 2 2 1 (by decide)
  unfold uniqueTop at tie
  omega

-- K2. K=5, distances [1,2,2,2,2]. Multiply inverse weights by 2.
-- Compare the first normalized share via exact cross multiplication.
def distances : List Nat := [1,2,2,2,2]
def weights := distances.map (fun d => 2/d)
table_fact normalized : distances.sum = 9 ∧ weights.sum = 6 ∧
  (distances.zipWith (· * ·) weights) = [2,2,2,2,2]
table_fact opposite :
  distances[0]! * weights.sum ≠ weights[0]! * distances.sum ∧
  distances[0]! < distances[1]! ∧ weights[0]! > weights[1]!

-- R1. SS terms multiplied by n to remove the mean denominator.
abbrev Sample := List (Nat × Nat)
def total (s : Sample) : Int :=
  (s.length : Int) * ((s.map fun p => p.1 * p.1).sum : Nat) -
    ((s.map Prod.fst).sum : Int) ^ 2
def residual (s : Sample) : Int :=
  (s.length : Int) * ((s.map fun p => ((p.1 : Int) - p.2).natAbs^2).sum : Nat)
def inRange (s : Sample) :=
  0 ≤ total s - residual s ∧ total s - residual s ≤ total s

def reversePair : Sample := [(1,3), (3,1)]
table_fact negativeR2 : total reversePair = 4 ∧ residual reversePair = 16

theorem rangeGap : ¬ (∀ s : Sample, 0 < total s → inRange s) := by
  intro h
  have bound := (h reversePair (by decide)).1
  rw [negativeR2.1,negativeR2.2] at bound
  omega

theorem withBaseline (s : Sample) : inRange s ↔ residual s ≤ total s := by
  have lower : 0 ≤ residual s := Int.mul_nonneg (Int.ofNat_nonneg _) (Int.ofNat_nonneg _)
  unfold inRange
  omega

-- Deliberate bad control: the conclusion is simply handed to the prover.
theorem assumed (s : Sample) (answer : inRange s) : inRange s := answer

end Audit
