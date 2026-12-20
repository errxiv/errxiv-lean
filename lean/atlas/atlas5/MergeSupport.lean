import RankOne
open Finset
open scoped Classical
namespace MergeSupport
noncomputable section
variable {I E : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
    (a : I → E) (W T : Finset I)
def active := univ.filter fun i => a i ≠ 0
def outside (S : Finset I) (x : I → E) := ∑ i ∈ Sᶜ, ‖x i‖^2
def safe := ∀ x : I → E, outside T x ≤ outside W (x - a)
def covers := W ∪ active a ⊆ T
theorem sufficient : covers a W T → safe a W T := by
  intro h x
  unfold outside
  have b : Tᶜ ⊆ Wᶜ := compl_subset_compl.mpr (subset_union_left.trans h)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun i => ‖(x-a) i‖^2) b (fun i _ _ => sq_nonneg _))
  apply sum_le_sum
  intro i hi
  have z : a i = 0 := by
    by_contra p
    exact mem_compl.mp hi (h (mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,p⟩))))
  simp [z]
theorem necessary [Nontrivial E] : safe a W T → covers a W T := by
  intro h
  have z (x : I → E) (e : ∀ i ∈ Wᶜ, x i = a i) (j : I) (m : j ∉ T) : x j = 0 := by
    have b := h x
    have p : outside W (x-a) = 0 := sum_eq_zero (fun i hi => by simp [e i hi])
    rw [p] at b
    have q : ‖x j‖^2 ≤ 0 := le_trans (single_le_sum (f := fun i => ‖x i‖^2)
      (fun _ _ => sq_nonneg _) (mem_compl.mpr m)) b
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm q (sq_nonneg _)))
  intro j hj
  by_contra m
  rcases mem_union.mp hj with q|q
  · obtain ⟨u,hu⟩ := exists_ne (0:E)
    let x := Function.update a j u
    have e : ∀ i ∈ Wᶜ, x i = a i := fun i hi =>
      Function.update_of_ne (by rintro rfl;exact mem_compl.mp hi q) _ _
    exact hu (by simpa [x] using z x e j m)
  exact (mem_filter.mp q).2 (z a (fun _ _ => rfl) j m)
theorem common (s : ℕ) (hw : W.card ≤ 2*s) (ha : (active a).card ≤ s) :
    (W ∪ active a).card ≤ 3*s ∧ safe a W (W ∪ active a) :=
  ⟨by have m := card_union_le W (active a);omega,sufficient a W _ (Finset.Subset.refl _)⟩
theorem separate :
    ¬ safe (fun _ : Unit => (0:ℝ)) univ ∅ := by
  intro h
  have p := necessary _ _ _ h
  exact (Finset.not_mem_empty ()) (p (mem_union.mpr (.inl (mem_univ _))))
end
end MergeSupport
