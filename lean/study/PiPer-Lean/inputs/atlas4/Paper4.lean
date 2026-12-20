import Cover
open Reading
namespace Paper4
inductive Paper where
  | W119997944 | W1630192938 | W1638511702 | W1675061566 | W1860736741 | W1948737560 | W1966946151 | W1967020502 | W1967357291 | W1983579205 | W1984305442 | W1988529089 | W1998812875 | W1998991750 | W1999788007 | W2004544971 | W2006262045 | W2010825468 | W2015418199 | W2017761965 | W2018784354 | W2018990310 | W2022098235 | W2023982864 | W2025223969 | W2025666718 | W2030254567 | W2037964547 | W2040167422 | W2051237969 | W2056636001 | W2058532290 | W2065321782 | W2072327470 | W2082473969 | W2082633388 | W2083080669 | W2093564504 | W2098996169 | W2100556411 | W2114748345 | W2116148865 | W2126444227 | W2127300249 | W2127455914 | W2128007683 | W2135660950 | W2135780853 | W2136863976 | W2142280715 | W2142971061 | W2147276092 | W2147846067 | W2149206122 | W2152374199 | W2154332973 | W2157969180 | W2160074925 | W2160979406 | W2163112044 | W2164452299 | W2171534739 | W2289917018 | W2508393166 | W2532988047 | W2552015277 | W2557873547 | W2963898043 | W2964026624
  deriving DecidableEq
open Paper
def family : Finset ℕ := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33].toFinset
def claims : Paper → Finset ℕ
  | W119997944 => [3].toFinset
  | W1630192938 => [28].toFinset
  | W1638511702 => [20,21].toFinset
  | W1675061566 => [33].toFinset
  | W1860736741 => [19].toFinset
  | W1948737560 => [2,3].toFinset
  | W1966946151 => [2,3].toFinset
  | W1967020502 => [9,10,12,18].toFinset
  | W1967357291 => [25].toFinset
  | W1983579205 => [9,10,12,13,17].toFinset
  | W1984305442 => [22].toFinset
  | W1988529089 => [3].toFinset
  | W1998812875 => [3].toFinset
  | W1998991750 => [16].toFinset
  | W1999788007 => [32].toFinset
  | W2004544971 => [26].toFinset
  | W2006262045 => [9,17,18].toFinset
  | W2010825468 => [4].toFinset
  | W2015418199 => [1].toFinset
  | W2017761965 => [1].toFinset
  | W2018784354 => [14,18].toFinset
  | W2018990310 => [19].toFinset
  | W2022098235 => [25].toFinset
  | W2023982864 => [22].toFinset
  | W2025223969 => [7].toFinset
  | W2025666718 => [26].toFinset
  | W2030254567 => [11,14,16].toFinset
  | W2037964547 => [33].toFinset
  | W2040167422 => [4].toFinset
  | W2051237969 => [7].toFinset
  | W2056636001 => [32].toFinset
  | W2058532290 => [11,14].toFinset
  | W2065321782 => [3].toFinset
  | W2072327470 => [23].toFinset
  | W2082473969 => [13,15].toFinset
  | W2082633388 => [28].toFinset
  | W2083080669 => [31].toFinset
  | W2093564504 => [1].toFinset
  | W2098996169 => [8].toFinset
  | W2100556411 => [27].toFinset
  | W2114748345 => [23].toFinset
  | W2116148865 => [30].toFinset
  | W2126444227 => [24].toFinset
  | W2127300249 => [6].toFinset
  | W2127455914 => [21].toFinset
  | W2128007683 => [8].toFinset
  | W2135660950 => [4].toFinset
  | W2135780853 => [24].toFinset
  | W2136863976 => [24].toFinset
  | W2142280715 => [9,13,15].toFinset
  | W2142971061 => [31].toFinset
  | W2147276092 => [24].toFinset
  | W2147846067 => [21].toFinset
  | W2149206122 => [5,6].toFinset
  | W2152374199 => [21].toFinset
  | W2154332973 => [20].toFinset
  | W2157969180 => [5].toFinset
  | W2160074925 => [21].toFinset
  | W2160979406 => [1,3].toFinset
  | W2163112044 => [6].toFinset
  | W2164452299 => [23].toFinset
  | W2171534739 => [6].toFinset
  | W2289917018 => [1].toFinset
  | W2508393166 => [27].toFinset
  | W2532988047 => [29].toFinset
  | W2552015277 => [29].toFinset
  | W2557873547 => [3].toFinset
  | W2963898043 => [2,3].toFinset
  | W2964026624 => [30].toFinset
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def reading : Finset Paper := [W1630192938,W1638511702,W1675061566,W1860736741,W1948737560,W1967020502,W1967357291,W1983579205,W1984305442,W1999788007,W2004544971,W2010825468,W2015418199,W2025223969,W2030254567,W2072327470,W2082473969,W2083080669,W2098996169,W2100556411,W2116148865,W2126444227,W2149206122,W2532988047].toFinset
theorem upper : covers family claims reading ∧ reading.card = 24 := by unfold covers; decide
def price0 : ℕ → ℕ
  | 1 => 2
  | 2 => 2
  | 4 => 2
  | 5 => 2
  | 7 => 2
  | 8 => 2
  | 10 => 1
  | 11 => 2
  | 15 => 2
  | 17 => 1
  | 18 => 1
  | 19 => 2
  | 20 => 2
  | 22 => 2
  | 23 => 2
  | 24 => 2
  | 25 => 2
  | 26 => 2
  | 27 => 2
  | 28 => 2
  | 29 => 2
  | 30 => 2
  | 31 => 2
  | 32 => 2
  | 33 => 2
  | _ => 0
theorem total0 : (∑ j ∈ family,price0 j) = 47 := by decide
theorem perPaper0 (p : Paper) : load family claims price0 p ≤ 2 := by cases p <;> decide
theorem lower0 (s : Finset Paper) (h : covers family claims s) : 24 ≤ s.card := by
  have t := packing _ _ _ h price0 (fun p _ => perPaper0 p)
  rw [total0] at t
  omega
def price1 : ℕ → ℕ
  | 1 => 2
  | 2 => 2
  | 4 => 2
  | 5 => 2
  | 7 => 2
  | 8 => 2
  | 10 => 1
  | 11 => 2
  | 15 => 2
  | 17 => 1
  | 18 => 1
  | 19 => 2
  | 20 => 2
  | 21 => 2
  | 22 => 2
  | 23 => 2
  | 24 => 2
  | 25 => 2
  | 26 => 2
  | 27 => 2
  | 28 => 2
  | 29 => 2
  | 30 => 2
  | 31 => 2
  | 32 => 2
  | 33 => 2
  | _ => 0
theorem total1 : (∑ j ∈ family,price1 j) = 49 := by decide
theorem perPaper1 (p : Paper) : p ≠ W1638511702 → load family claims price1 p ≤ 2 := by cases p <;> decide
theorem lower1 (s : Finset Paper) (h : covers family claims s) (missing : W1638511702 ∉ s) : 25 ≤ s.card := by
  have t := packing _ _ _ h price1 (fun p hp => perPaper1 p (fun eq => missing (eq ▸ hp)))
  rw [total1] at t
  omega
def price2 : ℕ → ℕ
  | 1 => 2
  | 2 => 2
  | 4 => 2
  | 5 => 2
  | 7 => 2
  | 8 => 2
  | 10 => 1
  | 11 => 2
  | 15 => 2
  | 16 => 2
  | 17 => 1
  | 18 => 1
  | 19 => 2
  | 20 => 2
  | 22 => 2
  | 23 => 2
  | 24 => 2
  | 25 => 2
  | 26 => 2
  | 27 => 2
  | 28 => 2
  | 29 => 2
  | 30 => 2
  | 31 => 2
  | 32 => 2
  | 33 => 2
  | _ => 0
theorem total2 : (∑ j ∈ family,price2 j) = 49 := by decide
theorem perPaper2 (p : Paper) : p ≠ W2030254567 → load family claims price2 p ≤ 2 := by cases p <;> decide
theorem lower2 (s : Finset Paper) (h : covers family claims s) (missing : W2030254567 ∉ s) : 25 ≤ s.card := by
  have t := packing _ _ _ h price2 (fun p hp => perPaper2 p (fun eq => missing (eq ▸ hp)))
  rw [total2] at t
  omega
def price3 : ℕ → ℕ
  | 1 => 2
  | 2 => 2
  | 4 => 2
  | 5 => 2
  | 6 => 2
  | 7 => 2
  | 8 => 2
  | 10 => 1
  | 11 => 2
  | 15 => 2
  | 17 => 1
  | 18 => 1
  | 19 => 2
  | 20 => 2
  | 22 => 2
  | 23 => 2
  | 24 => 2
  | 25 => 2
  | 26 => 2
  | 27 => 2
  | 28 => 2
  | 29 => 2
  | 30 => 2
  | 31 => 2
  | 32 => 2
  | 33 => 2
  | _ => 0
theorem total3 : (∑ j ∈ family,price3 j) = 49 := by decide
theorem perPaper3 (p : Paper) : p ≠ W2149206122 → load family claims price3 p ≤ 2 := by cases p <;> decide
theorem lower3 (s : Finset Paper) (h : covers family claims s) (missing : W2149206122 ∉ s) : 25 ≤ s.card := by
  have t := packing _ _ _ h price3 (fun p hp => perPaper3 p (fun eq => missing (eq ▸ hp)))
  rw [total3] at t
  omega
theorem essential (s : Finset Paper) (h : covers family claims s) (c : s.card ≤ 24) :
    W1638511702 ∈ s ∧ W2030254567 ∈ s ∧ W2149206122 ∈ s := by
  refine ⟨?_ ,?_ ,?_ ⟩
  · by_contra e
    have a := lower1 s h e
    omega
  · by_contra e
    have a := lower2 s h e
    omega
  · by_contra e
    have a := lower3 s h e
    omega
end Paper4
