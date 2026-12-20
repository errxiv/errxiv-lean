import SignalProfiles
open Finset LocalCert DualRepair RangeCert WeakSpark Sparse Orders Noisy FibreTest Fused
open scoped RealInnerProductSpace
namespace PaperLab
noncomputable section
open CompleteEight

namespace Grid
open JointLocal.Atom
variable (u b c d s : ℝ)

theorem mass : cost (vector u b c d) univ = 1 + |u| + massTail b c d := by
  norm_num [cost,vector,Fin.sum_univ_succ,massTail,add_assoc]

theorem counted :
    (supp (vector u b c d)).card =
    1 + (if u = 0 then 0 else 1) + (if b = 0 then 0 else 1) +
      (if c = 0 then 0 else 1) + (if d = 0 then 0 else 1) := by
  change (univ.filter fun i => vector u b c d i ≠ 0).card = _
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  simp [J,Fin.sum_univ_succ,vector,add_assoc]

theorem checkOne {z : X} {r : ℝ} (cap : ∀ i, |z i| ≤ r) (a : 0 ≤ r)
    (f : Finset J) (small : f.card ≤ 1) : cost z f ≤ r := by
  rcases f.eq_empty_or_nonempty with h|⟨i,t⟩
  · simpa [h,cost] using a
  · have e := eq_of_subset_of_card_le (singleton_subset_iff.mpr t)
      (by simpa using small : f.card ≤ ({i} : Finset J).card)
    rw [← e,cost,sum_singleton]
    exact cap _

theorem peak (p : s ≠ 0) (j : J) (maximal : ∀ i, |vector u b c d i| ≤ |vector u b c d j|) :
    (rsp (read u b c d s) 1 ↔ 2 * |vector u b c d j| < 1 + |u| + massTail b c d) ∧
    (optimal (read u b c d s) 1 ↔ 2 * |vector u b c d j| ≤ 1 + |u| + massTail b c d) := by
  have l := kernel u b c d s p
  rw [l.allStrict,l.allWeak,← mass]
  let v := vector u b c d
  have atJ : cost v {j} = |v j| := sum_singleton _ _
  have eq (f : Finset J) : cost v f + cost v fᶜ = cost v univ := RangeCert.split _ _
  have small (f : Finset J) (h : f.card ≤ 1) := checkOne maximal (abs_nonneg _) f h
  refine ⟨⟨fun h => ?_,fun h f b₁ => ?_⟩,⟨fun h => ?_,fun h f b₁ => ?_⟩⟩
  · linarith [h {j} (by simp),eq {j}]
  · linarith [small f b₁,eq f]
  · linarith [h {j} (by simp),eq {j}]
  · linarith [small f b₁,eq f]

theorem firstRow (n : ℕ) (p : s ≠ 0) (j : J) (maximal : ∀ i, |vector u b c d i| ≤ |vector u b c d j|)
    (gu : 2 * |vector u b c d j| < 1 + |u| + massTail b c d ↔ yes (input n) globalU)
    (gw : 2 * |vector u b c d j| ≤ 1 + |u| + massTail b c d ↔ yes (input n) globalL)
    (i : 2*1 < (supp (vector u b c d)).card ↔ yes (input n) inject)
    (d₀ : 2*1 ≤ (supp (vector u b c d)).card ↔ yes (input n) shortest)
    (g : 1 ≤ 2*s^2 ∧ s^2*|u| ≤ 1 ↔ yes (input n) gram)
    (a₀ : |u| < 1 + massTail b c d ↔ yes (input n) approx)
    (b₀ : |u| ≤ 1 + massTail b c d ↔ yes (input n) localL)
    (v : |u| < 1 + massTail b c d ↔ yes (input n) localU) :
    profile (read u b c d s) 1 one n := by
  obtain ⟨u₀,w⟩ := peak u b c d s p j maximal
  exact singleton u b c d s n 1 p le_rfl (u₀.trans gu) (w.trans gw) i d₀ g a₀ b₀ v

theorem secondRow (n : ℕ) (p : s ≠ 0) (viol : massTail b c d < 1 + |u|)
    (gu : ¬yes (input n) globalU) (gw : ¬yes (input n) globalL)
    (i : 2*2 < (supp (vector u b c d)).card ↔ yes (input n) inject)
    (d₀ : 2*2 ≤ (supp (vector u b c d)).card ↔ yes (input n) shortest)
    (g : 1 ≤ 2*s^2 ∧ s^2*|u| ≤ 1 ↔ yes (input n) gram)
    (a₀ : |u| < 1 + massTail b c d ↔ yes (input n) approx)
    (b₀ : |u| ≤ 1 + massTail b c d ↔ yes (input n) localL)
    (v : |u| < 1 + massTail b c d ↔ yes (input n) localU) :
    profile (read u b c d s) 2 one n := by
  have w := badW u b c d s p viol
  exact singleton u b c d s n 2 p (by decide)
    (iff_of_false (fun a => w (RangeCert.lower _ _ a)) gu) (iff_of_false w gw) i d₀ g a₀ b₀ v

theorem thirdRow (n : ℕ) (p : s ≠ 0) (viol : massTail b c d < 1 + |u|)
    (cert : |1+u| ≤ 3/8) (fail : massTail b c d ≤ |1+u|)
    (gu : ¬yes (input n) globalU) (gw : ¬yes (input n) globalL)
    (i : 2*2 < (supp (vector u b c d)).card ↔ yes (input n) inject)
    (d₀ : 2*2 ≤ (supp (vector u b c d)).card ↔ yes (input n) shortest)
    (g : ¬yes (input n) gram) (a₀ : yes (input n) approx)
    (b₀ : |1+u| ≤ massTail b c d ↔ yes (input n) localL) (m : ¬yes (input n) localU) :
    profile (read u b c d s) 2 two n := by
  have w := badW u b c d s p viol
  have l := kernel u b c d s p
  obtain ⟨approx,nog,notv,localw⟩ := doubleCase u b c d s p cert fail
  refine ⟨by rw [suppTwo];decide,?_⟩
  intro j
  cases j
  · exact iff_of_false (fun a => w (RangeCert.lower _ _ a)) gu
  · exact iff_of_false w gw
  · exact (l.distinguish 2).trans i
  · exact (l.lower 2).trans d₀
  · exact iff_of_false nog g
  · exact iff_of_true approx a₀
  · exact localw.trans b₀
  · exact iff_of_false notv m
end Grid
end
end PaperLab
