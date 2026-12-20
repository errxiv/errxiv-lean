import Scaling
open Hard Uniform Finset
namespace HardProjection
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]
variable (x y : I → ℝ) (k : ℕ)
def err (x y : I → ℝ) := ∑ i, (x i-y i)^2
def proj := sparse k y ∧ ∀ z, sparse k z → err x y ≤ err x z
def selected := ∃ s : Finset I, s.card = k ∧ largest x s ∧ cut s x = y
def check := ∃ s : Finset I, s.card = k ∧ fits s y ∧
  (∀ i ∈ s, x i = y i) ∧ ∀ i ∈ s, ∀ j ∉ s, |x j| ≤ |y i|
def powers (x : I → ℝ) (i : I) := (x i)^2
theorem split (s : Finset I) (h : fits s y) :
    err x y = M sᶜ (powers x) + ∑ i ∈ s, (x i-y i)^2 := by
  rw [err,← sum_add_sum_compl s,add_comm]
  congr 1
  exact sum_congr rfl fun j hj => by simp [powers,h _ (mem_compl.mp hj)]
theorem cutError (s : Finset I) : err x (cut s x) = M sᶜ (powers x) := by
  rw [split x _ s (fun i hi => by simp [cut,hi])]
  simp [sum_eq_zero (s:=s) (f:=fun i => (x i - cut s x i)^2)
    (fun i hi => by simp [cut,hi])]

omit [Fintype I] [DecidableEq I] in
theorem compare (i j : I) : |powers x i| ≤ |powers x j| ↔ |x i| ≤ |x j| := by
  simpa [powers,sq_abs] using (sq_le_sq₀ (abs_nonneg (x i)) (abs_nonneg (x j)))

theorem optimum : selected x y k → proj x y k := by
  rintro ⟨s,rfl,l,rfl⟩
  refine ⟨sparseCut x s,?_⟩
  rintro z ⟨u,cu,hu⟩
  have sq : largest (powers x) s := fun i hi j hj => (compare x j i).mpr (l i hi j hj)
  rw [cutError,split x z u hu]
  exact ((tailRule _ _).mp (select _ _ sq) u cu).trans
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _))

theorem converse (hk : k ≤ Fintype.card I) : proj x y k → selected x y k := by
  rintro ⟨⟨s,c,h⟩,best⟩
  obtain ⟨u,sub,_,cu⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ s) c (by simpa using hk)
  have hu : fits u y := fun i hi => h i (fun hs => hi (sub hs))
  have p := best (cut u x) (cu ▸ sparseCut x u)
  rw [split _ _ u hu,cutError] at p
  have eq : cut u x = y := by
    ext i
    by_cases hi : i ∈ u
    · have b := single_le_sum (f:=fun j => (x j - y j)^2) (fun _ _ => sq_nonneg _) hi
      rw [cut,if_pos hi]
      apply sub_eq_zero.mp
      apply sq_eq_zero_iff.mp
      exact le_antisymm (b.trans (by linarith)) (sq_nonneg _)
    · simp [cut,hi,hu _ hi]
  refine ⟨u,cu,?_,eq⟩
  have t : tail (powers x) u := by
    intro v hv
    have q := best (cut v x) ⟨v,hv.trans_eq cu,fun i hi => by simp [cut,hi]⟩
    rw [← eq,cutError,cutError] at q
    exact q
  have sq := exchange _ _ ((tailRule _ _).mpr t)
  exact fun i hi j hj => (compare x j i).mp (sq i hi j hj)

omit [Fintype I] in
theorem criterion : selected x y k ↔ check x y k := by
  constructor
  · rintro ⟨s,c,h,rfl⟩
    exact ⟨s,c,fun i hi => by simp [cut,hi],fun i hi => by simp [cut,hi],
      fun i hi j hj => by simpa [cut,hi] using h i hi j hj⟩
  · rintro ⟨s,c,h,e,b⟩
    refine ⟨s,c,fun i hi j hj => by rw [e i hi];exact b i hi j hj,?_⟩
    ext i
    by_cases hi : i ∈ s
    · simp [cut,hi,e i hi]
    · simp [cut,hi,h i hi]
end
end HardProjection
