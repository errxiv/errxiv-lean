import Paper5
open Paper5 Paper5.Paper Reading Finset
namespace SourceRisk
set_option maxHeartbeats 6000000
def flags : Finset Paper := [W1675061566,W1922757677,W1980454827,W1984305442,W2018784354,W2023982864,W2028191993,W2037964547,W2044762091,W2083080669,W2114748345,W2115139597,W2120961178,W2128007683,W2132702454,W2137198385,W2140466267,W2160396672,W2162451874,W2164094257,W2565293665,W2962738640].toFinset
def special : Finset ℕ := [1,28,52,54,55].toFinset
def high : ℕ → ℕ := fun j => if j = 37 then 2 else price5 j

theorem highCost : (∑ j ∈ family,high j) = 83 := by decide
theorem cap (p : Paper) : p ≠ W2044762091 → load family claims high p ≤ 2 := by
  cases p <;> decide
theorem alt (s : Finset Paper) (h : covers family claims s) (n : W2044762091 ∉ s) :
    42 ≤ s.card := by
  have k := packing _ _ _ h high (fun p hp => cap p (fun e => n (e ▸ hp)))
  rw [highCost] at k
  omega
theorem marked (p : Paper) :
    (∃ j ∈ special, j ∈ claims p) → p ∈ flags ∧ p ≠ W2044762091 := by
  cases p <;> decide
theorem budget (p : Paper) : load special claims (fun _ => 2) p ≤ 2 := by
  cases p <;> decide
theorem five (s : Finset Paper) (h : covers family claims s) :
    5 ≤ ((s ∩ flags).erase W2044762091).card := by
  have z : covers special claims ((s ∩ flags).erase W2044762091) := by
    intro j m
    obtain ⟨p,hp,t⟩ := h j ((by decide : special ⊆ family) m)
    obtain ⟨a,b⟩ := marked p ⟨j,m,t⟩
    exact ⟨p,mem_erase.mpr ⟨b,mem_inter.mpr ⟨hp,a⟩⟩,t⟩
  have e := packing _ _ _ z (fun _ => 2) (fun p _ => budget p)
  rw [show (∑ _j ∈ special, (2:ℕ)) = 10 by decide] at e
  omega
theorem frontier (s : Finset Paper) (h : covers family claims s) :
    (40 ≤ s.card ∧ 6 ≤ (s ∩ flags).card) ∨ (42 ≤ s.card ∧ 5 ≤ (s ∩ flags).card) := by
  have b := five s h
  by_cases e : W2044762091 ∈ s
  · have m : W2044762091 ∈ s ∩ flags := mem_inter.mpr ⟨e,by decide⟩
    rw [card_erase_of_mem m] at b
    exact Or.inl ⟨lower0 s h,by omega⟩
  · exact Or.inr ⟨alt s h e,b.trans (card_le_card (erase_subset _ _))⟩

def list40 : Finset Paper := [W1566625883,W1630192938,W1638511702,W1675061566,W1860736741,W1922757677,W1948737560,W1967020502,W1967357291,W1974335001,W1976709621,W1978885364,W1983579205,W1984305442,W1986184145,W1988529089,W1988828143,W1993335267,W1998310695,W1999788007,W2004544971,W2006579621,W2010825468,W2017761965,W2025223969,W2030254567,W2044762091,W2072327470,W2082473969,W2098996169,W2100556411,W2112405755,W2116148865,W2119323121,W2126444227,W2142971061,W2149206122,W2162451874,W2164094257,W2532988047].toFinset
theorem attain40 : covers family claims list40 ∧ list40.card = 40 ∧
    (list40 ∩ flags).card = 6 := by unfold covers; decide

def list42 : Finset Paper := [W1566625883,W1630192938,W1638511702,W1675061566,W1774526428,W1860736741,W1922757677,W1948737560,W1967020502,W1967357291,W1974335001,W1976709621,W1978885364,W1983579205,W1984305442,W1986184145,W1988529089,W1988828143,W1993335267,W1998310695,W1999788007,W2004544971,W2006579621,W2010825468,W2017761965,W2025223969,W2030254567,W2064436512,W2072327470,W2082473969,W2096504426,W2098996169,W2100556411,W2112405755,W2116148865,W2119323121,W2126444227,W2142971061,W2149206122,W2162451874,W2164094257,W2532988047].toFinset
theorem attain42 : covers family claims list42 ∧ list42.card = 42 ∧
    (list42 ∩ flags).card = 5 := by unfold covers; decide
end SourceRisk
