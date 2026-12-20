import Cover
open Reading
namespace Paper5
inductive Paper where
  | W119997944 | W1566625883 | W1630192938 | W1638511702 | W1675061566 | W1774526428 | W1860736741 | W1922757677 | W1948737560 | W1966946151 | W1967020502 | W1967357291 | W1974335001 | W1974499748 | W1976709621 | W1978885364 | W1980454827 | W1983579205 | W1984305442 | W1986184145 | W1988529089 | W1988828143 | W1993335267 | W1998310695 | W1998812875 | W1998991750 | W1999788007 | W2004544971 | W2006262045 | W2006579621 | W2010825468 | W2011240585 | W2011359124 | W2015418199 | W2017761965 | W2018784354 | W2018990310 | W2019741018 | W2022098235 | W2023982864 | W2025223969 | W2025666718 | W2028191993 | W2030254567 | W2037964547 | W2040167422 | W2044762091 | W2051237969 | W2056636001 | W2058532290 | W2064436512 | W2065321782 | W2072327470 | W2082473969 | W2082633388 | W2083080669 | W2083138589 | W2087445541 | W2090778665 | W2093564504 | W2096504426 | W2098996169 | W2100556411 | W2112405755 | W2114503967 | W2114748345 | W2115139597 | W2116148865 | W2119323121 | W2120961178 | W2126444227 | W2127114523 | W2127300249 | W2127455914 | W2128007683 | W2132702454 | W2135660950 | W2135780853 | W2136863976 | W2137198385 | W2137959902 | W2140466267 | W2142280715 | W2142971061 | W2147276092 | W2147846067 | W2149206122 | W2152374199 | W2153609494 | W2154332973 | W2157969180 | W2160074925 | W2160396672 | W2160979406 | W2162451874 | W2163112044 | W2164094257 | W2164452299 | W2164696938 | W2166207339 | W2171534739 | W2289917018 | W2508393166 | W2532988047 | W2552015277 | W2557873547 | W2565293665 | W2962738640 | W2963898043 | W2964026624
  deriving DecidableEq
open Paper
def family : Finset ℕ := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55].toFinset
def claims : Paper → Finset ℕ
  | W119997944 => [8].toFinset
  | W1566625883 => [51].toFinset
  | W1630192938 => [46].toFinset
  | W1638511702 => [26,27].toFinset
  | W1675061566 => [55].toFinset
  | W1774526428 => [37].toFinset
  | W1860736741 => [24,25].toFinset
  | W1922757677 => [52].toFinset
  | W1948737560 => [5,8].toFinset
  | W1966946151 => [5,8].toFinset
  | W1967020502 => [17,18,19,23].toFinset
  | W1967357291 => [12,13].toFinset
  | W1974335001 => [14].toFinset
  | W1974499748 => [34].toFinset
  | W1976709621 => [34,35].toFinset
  | W1978885364 => [39].toFinset
  | W1980454827 => [14].toFinset
  | W1983579205 => [17,18,19,20,22].toFinset
  | W1984305442 => [28].toFinset
  | W1986184145 => [48].toFinset
  | W1988529089 => [7,8].toFinset
  | W1988828143 => [45].toFinset
  | W1993335267 => [2].toFinset
  | W1998310695 => [40].toFinset
  | W1998812875 => [8].toFinset
  | W1998991750 => [43].toFinset
  | W1999788007 => [53].toFinset
  | W2004544971 => [32].toFinset
  | W2006262045 => [17,22,23].toFinset
  | W2006579621 => [31].toFinset
  | W2010825468 => [9].toFinset
  | W2011240585 => [12].toFinset
  | W2011359124 => [25].toFinset
  | W2015418199 => [4].toFinset
  | W2017761965 => [4,6].toFinset
  | W2018784354 => [23].toFinset
  | W2018990310 => [24,25].toFinset
  | W2019741018 => [51].toFinset
  | W2022098235 => [13].toFinset
  | W2023982864 => [28].toFinset
  | W2025223969 => [15].toFinset
  | W2025666718 => [32].toFinset
  | W2028191993 => [31].toFinset
  | W2030254567 => [41,42,43].toFinset
  | W2037964547 => [55].toFinset
  | W2040167422 => [9].toFinset
  | W2044762091 => [33,36,37].toFinset
  | W2051237969 => [15].toFinset
  | W2056636001 => [53].toFinset
  | W2058532290 => [41,42].toFinset
  | W2064436512 => [36].toFinset
  | W2065321782 => [7,8].toFinset
  | W2072327470 => [29].toFinset
  | W2082473969 => [20,21].toFinset
  | W2082633388 => [46].toFinset
  | W2083080669 => [50].toFinset
  | W2083138589 => [25].toFinset
  | W2087445541 => [39].toFinset
  | W2090778665 => [48].toFinset
  | W2093564504 => [4].toFinset
  | W2096504426 => [33].toFinset
  | W2098996169 => [16].toFinset
  | W2100556411 => [44].toFinset
  | W2112405755 => [38].toFinset
  | W2114503967 => [35].toFinset
  | W2114748345 => [29].toFinset
  | W2115139597 => [1].toFinset
  | W2116148865 => [49].toFinset
  | W2119323121 => [3].toFinset
  | W2120961178 => [39].toFinset
  | W2126444227 => [30].toFinset
  | W2127114523 => [45].toFinset
  | W2127300249 => [11].toFinset
  | W2127455914 => [27].toFinset
  | W2128007683 => [16].toFinset
  | W2132702454 => [40].toFinset
  | W2135660950 => [9].toFinset
  | W2135780853 => [30].toFinset
  | W2136863976 => [30].toFinset
  | W2137198385 => [52].toFinset
  | W2137959902 => [3].toFinset
  | W2140466267 => [38].toFinset
  | W2142280715 => [17,20,21].toFinset
  | W2142971061 => [50].toFinset
  | W2147276092 => [30].toFinset
  | W2147846067 => [27].toFinset
  | W2149206122 => [10,11].toFinset
  | W2152374199 => [27].toFinset
  | W2153609494 => [33,34].toFinset
  | W2154332973 => [26].toFinset
  | W2157969180 => [10].toFinset
  | W2160074925 => [27].toFinset
  | W2160396672 => [45].toFinset
  | W2160979406 => [4,8].toFinset
  | W2162451874 => [54].toFinset
  | W2163112044 => [11].toFinset
  | W2164094257 => [1].toFinset
  | W2164452299 => [29].toFinset
  | W2164696938 => [2].toFinset
  | W2166207339 => [38].toFinset
  | W2171534739 => [11].toFinset
  | W2289917018 => [4,6].toFinset
  | W2508393166 => [44].toFinset
  | W2532988047 => [47].toFinset
  | W2552015277 => [47].toFinset
  | W2557873547 => [8].toFinset
  | W2565293665 => [31].toFinset
  | W2962738640 => [54].toFinset
  | W2963898043 => [5,8].toFinset
  | W2964026624 => [49].toFinset
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def reading : Finset Paper := [W1566625883,W1630192938,W1638511702,W1675061566,W1860736741,W1922757677,W1948737560,W1967020502,W1967357291,W1974335001,W1976709621,W1978885364,W1983579205,W1984305442,W1986184145,W1988529089,W1988828143,W1993335267,W1998310695,W1999788007,W2004544971,W2006579621,W2010825468,W2017761965,W2025223969,W2030254567,W2044762091,W2072327470,W2082473969,W2083080669,W2098996169,W2100556411,W2112405755,W2115139597,W2116148865,W2119323121,W2126444227,W2149206122,W2162451874,W2532988047].toFinset
theorem upper : covers family claims reading ∧ reading.card = 40 := by unfold covers; decide
def price0 : ℕ → ℕ
  | 1 => 2
  | 2 => 2
  | 3 => 2
  | 4 => 2
  | 5 => 2
  | 7 => 2
  | 9 => 2
  | 10 => 2
  | 12 => 2
  | 14 => 2
  | 15 => 2
  | 16 => 2
  | 18 => 1
  | 21 => 2
  | 22 => 1
  | 23 => 1
  | 24 => 2
  | 26 => 2
  | 28 => 2
  | 29 => 2
  | 30 => 2
  | 31 => 2
  | 32 => 2
  | 33 => 2
  | 35 => 2
  | 38 => 2
  | 39 => 2
  | 40 => 2
  | 41 => 2
  | 44 => 2
  | 45 => 2
  | 46 => 2
  | 47 => 2
  | 48 => 2
  | 49 => 2
  | 50 => 2
  | 51 => 2
  | 52 => 2
  | 53 => 2
  | 54 => 2
  | 55 => 2
  | _ => 0
theorem total0 : (∑ j ∈ family,price0 j) = 79 := by decide
theorem perPaper0 (p : Paper) : load family claims price0 p ≤ 2 := by cases p <;> decide
theorem lower0 (s : Finset Paper) (h : covers family claims s) : 40 ≤ s.card := by
  have t := packing _ _ _ h price0 (fun p _ => perPaper0 p)
  rw [total0] at t
  omega
def price1 : ℕ → ℕ
  | 1 => 2
  | 2 => 2
  | 3 => 2
  | 4 => 2
  | 5 => 2
  | 7 => 2
  | 9 => 2
  | 10 => 2
  | 12 => 2
  | 14 => 2
  | 15 => 2
  | 16 => 2
  | 18 => 1
  | 21 => 2
  | 22 => 1
  | 23 => 1
  | 24 => 2
  | 26 => 2
  | 27 => 2
  | 28 => 2
  | 29 => 2
  | 30 => 2
  | 31 => 2
  | 32 => 2
  | 33 => 2
  | 35 => 2
  | 38 => 2
  | 39 => 2
  | 40 => 2
  | 41 => 2
  | 44 => 2
  | 45 => 2
  | 46 => 2
  | 47 => 2
  | 48 => 2
  | 49 => 2
  | 50 => 2
  | 51 => 2
  | 52 => 2
  | 53 => 2
  | 54 => 2
  | 55 => 2
  | _ => 0
theorem total1 : (∑ j ∈ family,price1 j) = 81 := by decide
theorem perPaper1 (p : Paper) : p ≠ W1638511702 → load family claims price1 p ≤ 2 := by cases p <;> decide
theorem lower1 (s : Finset Paper) (h : covers family claims s) (missing : W1638511702 ∉ s) : 41 ≤ s.card := by
  have t := packing _ _ _ h price1 (fun p hp => perPaper1 p (fun eq => missing (eq ▸ hp)))
  rw [total1] at t
  omega
def price2 : ℕ → ℕ
  | 1 => 2
  | 2 => 2
  | 3 => 2
  | 4 => 2
  | 5 => 2
  | 7 => 2
  | 9 => 2
  | 10 => 2
  | 12 => 2
  | 13 => 2
  | 14 => 2
  | 15 => 2
  | 16 => 2
  | 18 => 1
  | 21 => 2
  | 22 => 1
  | 23 => 1
  | 24 => 2
  | 26 => 2
  | 28 => 2
  | 29 => 2
  | 30 => 2
  | 31 => 2
  | 32 => 2
  | 33 => 2
  | 35 => 2
  | 38 => 2
  | 39 => 2
  | 40 => 2
  | 41 => 2
  | 44 => 2
  | 45 => 2
  | 46 => 2
  | 47 => 2
  | 48 => 2
  | 49 => 2
  | 50 => 2
  | 51 => 2
  | 52 => 2
  | 53 => 2
  | 54 => 2
  | 55 => 2
  | _ => 0
theorem total2 : (∑ j ∈ family,price2 j) = 81 := by decide
theorem perPaper2 (p : Paper) : p ≠ W1967357291 → load family claims price2 p ≤ 2 := by cases p <;> decide
theorem lower2 (s : Finset Paper) (h : covers family claims s) (missing : W1967357291 ∉ s) : 41 ≤ s.card := by
  have t := packing _ _ _ h price2 (fun p hp => perPaper2 p (fun eq => missing (eq ▸ hp)))
  rw [total2] at t
  omega
def price3 : ℕ → ℕ
  | 1 => 2
  | 2 => 2
  | 3 => 2
  | 4 => 2
  | 5 => 2
  | 7 => 2
  | 9 => 2
  | 10 => 2
  | 12 => 2
  | 14 => 2
  | 15 => 2
  | 16 => 2
  | 18 => 1
  | 21 => 2
  | 22 => 1
  | 23 => 1
  | 24 => 2
  | 26 => 2
  | 28 => 2
  | 29 => 2
  | 30 => 2
  | 31 => 2
  | 32 => 2
  | 34 => 2
  | 35 => 2
  | 36 => 2
  | 38 => 2
  | 39 => 2
  | 40 => 2
  | 41 => 2
  | 44 => 2
  | 45 => 2
  | 46 => 2
  | 47 => 2
  | 48 => 2
  | 49 => 2
  | 50 => 2
  | 51 => 2
  | 52 => 2
  | 53 => 2
  | 54 => 2
  | 55 => 2
  | _ => 0
theorem total3 : (∑ j ∈ family,price3 j) = 81 := by decide
theorem perPaper3 (p : Paper) : p ≠ W1976709621 → load family claims price3 p ≤ 2 := by cases p <;> decide
theorem lower3 (s : Finset Paper) (h : covers family claims s) (missing : W1976709621 ∉ s) : 41 ≤ s.card := by
  have t := packing _ _ _ h price3 (fun p hp => perPaper3 p (fun eq => missing (eq ▸ hp)))
  rw [total3] at t
  omega
def price4 : ℕ → ℕ
  | 1 => 2
  | 2 => 2
  | 3 => 2
  | 4 => 2
  | 5 => 2
  | 7 => 2
  | 9 => 2
  | 10 => 2
  | 12 => 2
  | 14 => 2
  | 15 => 2
  | 16 => 2
  | 18 => 1
  | 21 => 2
  | 22 => 1
  | 23 => 1
  | 24 => 2
  | 26 => 2
  | 28 => 2
  | 29 => 2
  | 30 => 2
  | 31 => 2
  | 32 => 2
  | 33 => 2
  | 35 => 2
  | 38 => 2
  | 39 => 2
  | 40 => 2
  | 41 => 2
  | 43 => 2
  | 44 => 2
  | 45 => 2
  | 46 => 2
  | 47 => 2
  | 48 => 2
  | 49 => 2
  | 50 => 2
  | 51 => 2
  | 52 => 2
  | 53 => 2
  | 54 => 2
  | 55 => 2
  | _ => 0
theorem total4 : (∑ j ∈ family,price4 j) = 81 := by decide
theorem perPaper4 (p : Paper) : p ≠ W2030254567 → load family claims price4 p ≤ 2 := by cases p <;> decide
theorem lower4 (s : Finset Paper) (h : covers family claims s) (missing : W2030254567 ∉ s) : 41 ≤ s.card := by
  have t := packing _ _ _ h price4 (fun p hp => perPaper4 p (fun eq => missing (eq ▸ hp)))
  rw [total4] at t
  omega
def price5 : ℕ → ℕ
  | 1 => 2
  | 2 => 2
  | 3 => 2
  | 4 => 2
  | 5 => 2
  | 7 => 2
  | 9 => 2
  | 10 => 2
  | 12 => 2
  | 14 => 2
  | 15 => 2
  | 16 => 2
  | 18 => 1
  | 21 => 2
  | 22 => 1
  | 23 => 1
  | 24 => 2
  | 26 => 2
  | 28 => 2
  | 29 => 2
  | 30 => 2
  | 31 => 2
  | 32 => 2
  | 33 => 2
  | 35 => 2
  | 36 => 2
  | 38 => 2
  | 39 => 2
  | 40 => 2
  | 41 => 2
  | 44 => 2
  | 45 => 2
  | 46 => 2
  | 47 => 2
  | 48 => 2
  | 49 => 2
  | 50 => 2
  | 51 => 2
  | 52 => 2
  | 53 => 2
  | 54 => 2
  | 55 => 2
  | _ => 0
theorem total5 : (∑ j ∈ family,price5 j) = 81 := by decide
theorem perPaper5 (p : Paper) : p ≠ W2044762091 → load family claims price5 p ≤ 2 := by cases p <;> decide
theorem lower5 (s : Finset Paper) (h : covers family claims s) (missing : W2044762091 ∉ s) : 41 ≤ s.card := by
  have t := packing _ _ _ h price5 (fun p hp => perPaper5 p (fun eq => missing (eq ▸ hp)))
  rw [total5] at t
  omega
def price6 : ℕ → ℕ
  | 1 => 2
  | 2 => 2
  | 3 => 2
  | 4 => 2
  | 5 => 2
  | 7 => 2
  | 9 => 2
  | 10 => 2
  | 11 => 2
  | 12 => 2
  | 14 => 2
  | 15 => 2
  | 16 => 2
  | 18 => 1
  | 21 => 2
  | 22 => 1
  | 23 => 1
  | 24 => 2
  | 26 => 2
  | 28 => 2
  | 29 => 2
  | 30 => 2
  | 31 => 2
  | 32 => 2
  | 33 => 2
  | 35 => 2
  | 38 => 2
  | 39 => 2
  | 40 => 2
  | 41 => 2
  | 44 => 2
  | 45 => 2
  | 46 => 2
  | 47 => 2
  | 48 => 2
  | 49 => 2
  | 50 => 2
  | 51 => 2
  | 52 => 2
  | 53 => 2
  | 54 => 2
  | 55 => 2
  | _ => 0
theorem total6 : (∑ j ∈ family,price6 j) = 81 := by decide
theorem perPaper6 (p : Paper) : p ≠ W2149206122 → load family claims price6 p ≤ 2 := by cases p <;> decide
theorem lower6 (s : Finset Paper) (h : covers family claims s) (missing : W2149206122 ∉ s) : 41 ≤ s.card := by
  have t := packing _ _ _ h price6 (fun p hp => perPaper6 p (fun eq => missing (eq ▸ hp)))
  rw [total6] at t
  omega
theorem essential (s : Finset Paper) (h : covers family claims s) (c : s.card ≤ 40) :
    W1638511702 ∈ s ∧ W1967357291 ∈ s ∧ W1976709621 ∈ s ∧ W2030254567 ∈ s ∧ W2044762091 ∈ s ∧ W2149206122 ∈ s := by
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · by_contra e
    have a := lower1 s h e
    omega
  · by_contra e
    have a := lower2 s h e
    omega
  · by_contra e
    have a := lower3 s h e
    omega
  · by_contra e
    have a := lower4 s h e
    omega
  · by_contra e
    have a := lower5 s h e
    omega
  · by_contra e
    have a := lower6 s h e
    omega
end Paper5
