import DegreeLog
open Finset
namespace NeighborMass
noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (f : I → Finset J) (k : ℕ) (b : ℝ)
def expands := ∀ S : Finset I, S.card ≤ k → b*S.card ≤ ((S.biUnion f).card:ℝ)
def weighted := ∀ S : Finset I, S.card ≤ k → ∀ x : I → ℝ, (∀ i ∈ S, 0 ≤ x i) →
    ∀ y : J → ℝ, (∀ j, 0 ≤ y j) → (∀ i ∈ S, ∀ j ∈ f i, x i ≤ y j) →
    b * (∑ i ∈ S, x i) ≤ ∑ j, y j

omit [Fintype I] [DecidableEq I] in
theorem count : weighted f k b → expands f k b := by
  intro a S h
  let U := S.biUnion f
  let y := fun j => if j ∈ U then (1:ℝ) else 0
  have q := a S h (fun _ => 1) (fun _ _ => zero_le_one) y
    (by intro j;unfold y;split <;> norm_num)
    (fun i hi j hj => by simp [y,show j ∈ U from mem_biUnion.mpr ⟨i,hi,hj⟩])
  change b * S.card ≤ (U.card : ℝ)
  simpa [y,← sum_filter] using q
omit [Fintype I] in
theorem lift : expands f k b → weighted f k b := by
  intro a S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro h x p y q edge
    rcases S.eq_empty_or_nonempty with r|r
    · rw [r,sum_empty,mul_zero];exact sum_nonneg fun j _ => q j
    obtain ⟨i,hi,m⟩ := S.exists_min_image x r
    let U := S.biUnion f
    let x' := fun t => x t - x i
    let y' := fun j => y j - (if j ∈ U then x i else 0)
    have y0 (j) : 0 ≤ y' j := by
      unfold y'
      split
      next g =>
        obtain ⟨t,ht,jt⟩ := mem_biUnion.mp g
        exact sub_nonneg.mpr ((m t ht).trans (edge t ht _ jt))
      next => exact sub_nonneg.mpr (q j)
    have smaller := ih (S.erase i) (erase_ssubset hi) ((card_le_card (erase_subset i S)).trans h)
      x' (fun t ht => sub_nonneg.mpr (m t (mem_erase.mp ht).2)) y' y0 (by
        intro t ht j hj
        have u := (mem_erase.mp ht).2
        have e : j ∈ U := mem_biUnion.mpr ⟨t,u,hj⟩
        simpa only [x',y',if_pos e] using sub_le_sub_right (edge t u j hj) (x i))
    have dx : ∑ t ∈ S.erase i,x' t = (∑ t ∈ S, x t) - S.card*x i := by
      have u := add_sum_erase S x' hi
      have v : x' i = 0 := sub_self _
      rw [v,zero_add] at u
      rw [u]
      simp [x',sum_sub_distrib]
    have dy : ∑ j,y' j = (∑ j, y j) - U.card*x i := by
      simp [y',sum_sub_distrib,← sum_filter]
    rw [dx,dy] at smaller
    have z : b*S.card*x i ≤ U.card*x i := mul_le_mul_of_nonneg_right (a S h) (p i hi)
    linarith
end
end NeighborMass
