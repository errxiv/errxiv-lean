import RangeCert
open Finset RangeCert
namespace MedianBound
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
def slide (x : I → ℝ) (t : ℝ) : I → ℝ := fun i => x i - t
def value (x : I → ℝ) (t : ℝ) := cost (slide x t) univ
def best (x : I → ℝ) (t : ℝ) := ∀ u, value x t ≤ value x u

theorem majority (B : Finset I) (b : Bᶜ.card < B.card) (x : I → ℝ)
    (u t : ℝ) (d : ℝ) (p : 0 < d) (a : |u-t| ≤ d)
    (h : ∀ i ∈ B, |x i - u| + d ≤ |x i - t|) : value x u < value x t := by
  have core : cost (slide x u) B + B.card*d ≤ cost (slide x t) B := by
    simpa [cost,slide,sum_add_distrib] using (sum_le_sum h)
  have side : cost (slide x u) Bᶜ ≤ cost (slide x t) Bᶜ + (Bᶜ.card:ℝ)*d := by
    have z (i : I) (_ : i ∈ Bᶜ) : |x i-u| ≤ |x i-t| + d := by
      have q := abs_sub_le (x i) t u
      rw [abs_sub_comm t u] at q
      linarith
    simpa [cost,slide,sum_add_distrib] using sum_le_sum z
  have strict := mul_lt_mul_of_pos_right (show (Bᶜ.card:ℝ) < B.card by exact_mod_cast b) p
  unfold value cost
  rw [← sum_add_sum_compl B,← sum_add_sum_compl B (fun i => |slide x t i|)]
  unfold cost at core side
  linarith

theorem inside (B : Finset I) (b : Bᶜ.card < B.card)
    (x : I → ℝ) (t r : ℝ) (_p : 0 ≤ r) (hx : ∀ i ∈ B, |x i| ≤ r) (m : best x t) :
    |t| ≤ r := by
  rw [abs_le]
  constructor
  · by_contra! e
    apply not_lt.mpr (m (-r))
    refine majority B b x (-r) t (-r-t) (by linarith) (by rw [abs_of_pos (by linarith : 0 < -r-t)]) ?_
    intro i h
    have l := (abs_le.mp (hx i h)).1
    rw [abs_of_nonneg (by linarith : 0 ≤ x i- -r),abs_of_nonneg (by linarith : 0 ≤ x i-t)]
    linarith
  · by_contra! e
    apply not_lt.mpr (m r)
    refine majority B b x r t (t-r) (by linarith) ?_ ?_
    · rw [abs_of_neg (by linarith : r-t<0)];linarith
    intro i h
    have l := (abs_le.mp (hx i h)).2
    rw [abs_of_nonpos (by linarith : x i-r ≤ 0),abs_of_nonpos (by linarith : x i-t ≤ 0)]
    linarith

theorem tail (x : I → ℝ) (t : ℝ) (m : best x t) (s : ℕ) (n : Fintype.card I = 2*s+1)
    (K : Finset I) (hk : K.card ≤ s) : ((s:ℝ)+1-K.card)*|t| ≤ cost x Kᶜ := by
  let B := univ.filter fun i => |x i| < |t|
  have small : B.card ≤ s := by
    by_contra! large
    have h : Bᶜ.card < B.card := by rw [card_compl,n];omega
    have ne : B.Nonempty := card_pos.mp (by omega)
    obtain ⟨i,hi,top⟩ := B.exists_max_image (fun j => |x j|) ne
    exact (not_lt.mpr (inside B h x t _ (abs_nonneg _) top m)) (mem_filter.mp hi).2
  let D := Kᶜ \ B
  have size : s+1 ≤ D.card + K.card := by
    have le : Kᶜ.card ≤ D.card + B.card := by
      apply le_trans _ (card_union_le D B)
      apply card_le_card
      intro i hi
      by_cases hb : i ∈ B
      · exact mem_union_right _ hb
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,hb⟩)
    rw [card_compl,n] at le;omega
  have atLeast : (s:ℝ)+1-K.card ≤ D.card := by
    rw [sub_le_iff_le_add];exact_mod_cast size
  have cap (i : I) (hi : i ∈ D) : |t| ≤ |x i| := le_of_not_gt (fun e =>
    (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,e⟩))
  refine (mul_le_mul_of_nonneg_right atLeast (abs_nonneg t)).trans ?_
  have l : (D.card:ℝ)*|t| ≤ ∑ i ∈ D, |x i| := by simpa using sum_le_sum cap
  exact l.trans (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => abs_nonneg _))
end
end MedianBound
