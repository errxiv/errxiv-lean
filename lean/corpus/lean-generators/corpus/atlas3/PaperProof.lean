import Cover
namespace Reading
inductive Paper where
  | W119997944 | W1630192938 | W1638511702 | W1675061566 | W1948737560 | W1966946151 | W1967020502 | W1967357291 | W1983579205 | W1984305442 | W1988529089 | W1998812875 | W1998991750 | W1999788007 | W2004544971 | W2006262045 | W2010825468 | W2015418199 | W2017761965 | W2018784354 | W2022098235 | W2023982864 | W2025666718 | W2030254567 | W2037964547 | W2040167422 | W2056636001 | W2058532290 | W2065321782 | W2072327470 | W2082473969 | W2082633388 | W2093564504 | W2114748345 | W2116148865 | W2126444227 | W2127455914 | W2135660950 | W2136863976 | W2142280715 | W2147846067 | W2149206122 | W2152374199 | W2157969180 | W2160074925 | W2160979406 | W2164452299 | W2289917018 | W2532988047 | W2552015277 | W2557873547 | W2963898043 | W2964026624
  deriving DecidableEq
open Paper
def family : Finset ℕ := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26].toFinset
def claims : Paper → Finset ℕ
  | W119997944 => [3].toFinset
  | W1630192938 => [22].toFinset
  | W1638511702 => [19].toFinset
  | W1675061566 => [26].toFinset
  | W1948737560 => [2,3].toFinset
  | W1966946151 => [2,3].toFinset
  | W1967020502 => [6,7,9,15].toFinset
  | W1967357291 => [20].toFinset
  | W1983579205 => [6,7,9,10,14].toFinset
  | W1984305442 => [16].toFinset
  | W1988529089 => [3].toFinset
  | W1998812875 => [3].toFinset
  | W1998991750 => [13].toFinset
  | W1999788007 => [25].toFinset
  | W2004544971 => [21].toFinset
  | W2006262045 => [6,14,15].toFinset
  | W2010825468 => [4].toFinset
  | W2015418199 => [1].toFinset
  | W2017761965 => [1].toFinset
  | W2018784354 => [11,15].toFinset
  | W2022098235 => [20].toFinset
  | W2023982864 => [16].toFinset
  | W2025666718 => [21].toFinset
  | W2030254567 => [8,11,13].toFinset
  | W2037964547 => [26].toFinset
  | W2040167422 => [4].toFinset
  | W2056636001 => [25].toFinset
  | W2058532290 => [8,11].toFinset
  | W2065321782 => [3].toFinset
  | W2072327470 => [17].toFinset
  | W2082473969 => [10,12].toFinset
  | W2082633388 => [22].toFinset
  | W2093564504 => [1].toFinset
  | W2114748345 => [17].toFinset
  | W2116148865 => [24].toFinset
  | W2126444227 => [18].toFinset
  | W2127455914 => [19].toFinset
  | W2135660950 => [4].toFinset
  | W2136863976 => [18].toFinset
  | W2142280715 => [6,10,12].toFinset
  | W2147846067 => [19].toFinset
  | W2149206122 => [5].toFinset
  | W2152374199 => [19].toFinset
  | W2157969180 => [5].toFinset
  | W2160074925 => [19].toFinset
  | W2160979406 => [1,3].toFinset
  | W2164452299 => [17].toFinset
  | W2289917018 => [1].toFinset
  | W2532988047 => [23].toFinset
  | W2552015277 => [23].toFinset
  | W2557873547 => [3].toFinset
  | W2963898043 => [2,3].toFinset
  | W2964026624 => [24].toFinset
def weights : ℕ → ℕ
  | 1 => 2
  | 2 => 2
  | 4 => 2
  | 5 => 2
  | 7 => 1
  | 8 => 2
  | 12 => 2
  | 14 => 1
  | 15 => 1
  | 16 => 2
  | 17 => 2
  | 18 => 2
  | 19 => 2
  | 20 => 2
  | 21 => 2
  | 22 => 2
  | 23 => 2
  | 24 => 2
  | 25 => 2
  | 26 => 2
  | _ => 0
def without : ℕ → ℕ
  | 1 => 2
  | 2 => 2
  | 4 => 2
  | 5 => 2
  | 7 => 1
  | 8 => 2
  | 12 => 2
  | 13 => 2
  | 14 => 1
  | 15 => 1
  | 16 => 2
  | 17 => 2
  | 18 => 2
  | 19 => 2
  | 20 => 2
  | 21 => 2
  | 22 => 2
  | 23 => 2
  | 24 => 2
  | 25 => 2
  | 26 => 2
  | _ => 0
def reading : Finset Paper := [W1630192938,W1638511702,W1675061566,W1948737560,W1967020502,W1967357291,W1983579205,W1984305442,W1999788007,W2004544971,W2010825468,W2015418199,W2030254567,W2072327470,W2082473969,W2116148865,W2126444227,W2149206122,W2532988047].toFinset
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
theorem upper : covers family claims reading ∧ reading.card = 19 := by
  unfold covers
  decide

theorem sums : (∑ i ∈ family,weights i) = 37 ∧ (∑ i ∈ family,without i) = 39 := by decide
theorem perPaper (p : Paper) :
    load family claims weights p ≤ 2 ∧ (p ≠ W2030254567 → load family claims without p ≤ 2) := by
  cases p <;> decide

theorem lower (s : Finset Paper) (h : covers family claims s) : 19 ≤ s.card := by
  have t := packing _ _ _ h weights (fun p _ => (perPaper p).1)
  rw [sums.1] at t
  omega

theorem essential (s : Finset Paper) (h : covers family claims s) (k : s.card ≤ 19) :
    W2030254567 ∈ s := by
  by_contra n
  have t := packing _ _ _ h without (fun p hp => (perPaper p).2 (fun eq => n (eq ▸ hp)))
  rw [sums.2] at t
  omega
end Reading
