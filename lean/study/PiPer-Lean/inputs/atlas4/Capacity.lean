import ScaleLink
open SmallP Sparse
namespace Capacity
noncomputable section
variable {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (A : (I → ℝ) →L[ℝ] F) (k : ℕ) (p : ℝ)
def half := ∀ x, A x = 0 → x ≠ 0 → ∀ s : Finset I, s.card ≤ k →
    2*mass p x s < mass p x Finset.univ
def normalized := ∀ x, A x = 0 → mass p x Finset.univ = 1 →
    ∀ s : Finset I, s.card ≤ k → mass p x s < 1/2
def safe := ∃ C : ℝ, 1 < C ∧ ∀ x, A x = 0 → ∀ s : Finset I, s.card ≤ k →
    C*mass p x s ≤ mass p x sᶜ
def stable := ∃ M : ℝ, 0 < M ∧ ∀ x y, A y = A x →
    mass p y Finset.univ ≤ mass p x Finset.univ →
    ∀ s : Finset I, s.card ≤ k → mass p (y-x) Finset.univ ≤ M * mass p x sᶜ
def budget := ∃ r : ℝ, 0 < r ∧ r < 1/2 ∧ ∀ x, A x = 0 → ∀ s : Finset I, s.card ≤ k →
    mass p x s ≤ r * mass p x Finset.univ
omit [DecidableEq I] [Fintype I] in
theorem nonnegative (x : I → ℝ) (s : Finset I) : 0 ≤ mass p x s :=
  Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
omit [DecidableEq I] in
theorem positive (x : I → ℝ) (e : x ≠ 0) : 0 < mass p x Finset.univ := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp e
  exact (Real.rpow_pos_of_pos (abs_pos.mpr h) _).trans_le
    (Finset.single_le_sum (f:=fun j => |x j|^p)
      (fun j _ => Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i))
theorem split (x : I → ℝ) (s : Finset I) :
    mass p x s + mass p x sᶜ = mass p x Finset.univ :=
  Finset.sum_add_sum_compl _ _
theorem halfRule : null A k p ↔ half A k p := by
  unfold null half
  constructor <;> intro a x z e s b <;> linarith [a x z e s b,split p x s]

omit [DecidableEq I] in
theorem unitRule (hp : 0 < p) : half A k p ↔ normalized A k p := by
  constructor
  · intro g x z e s b
    have ne : x ≠ 0 := by
      rintro rfl
      simp [mass,Real.zero_rpow hp.ne'] at e
    linarith [g x z ne s b]
  · intro g x z ne s b
    let u := mass p x Finset.univ
    have up : 0 < u := positive _ _ ne
    let t := (u⁻¹)^(1/p)
    have tp : 0 < t := Real.rpow_pos_of_pos (inv_pos.mpr up) _
    have e : |t|^p = u⁻¹ := by
      rw [abs_of_pos tp]
      unfold t
      rw [← Real.rpow_mul (inv_pos.mpr up).le,div_mul_cancel₀ _ hp.ne',Real.rpow_one]
    have unit : mass p (t • x) Finset.univ = 1 := by
      rw [homogeneous,e];exact inv_mul_cancel₀ up.ne'
    have a := g _ (by simp [z] : A (t • x) = 0) unit s b
    rw [homogeneous,e,← div_eq_inv_mul,div_lt_iff₀ up] at a
    change 2 * _ < u
    linarith

omit [DecidableEq I] [Fintype I] in
theorem cont (hp : 0 < p) (s : Finset I) : Continuous (fun x : I → ℝ => mass p x s) := by
  exact continuous_finset_sum _ fun i _ =>
    (Real.continuous_rpow_const hp.le).comp (continuous_apply i).abs

omit [DecidableEq I] in
theorem oneSet (hp : 0 < p) (a : half A k p) (s : Finset I) (b : s.card ≤ k) :
    ∃ r : ℝ, 0 < r ∧ r < 1/2 ∧ ∀ x, A x = 0 → mass p x s ≤ r*mass p x Finset.univ := by
  let ratio := fun x : I → ℝ => mass p x s / mass p x Finset.univ
  have ne (x : I → ℝ) (h : x ∈ directions A) : x ≠ 0 :=
    norm_ne_zero_iff.mp (h.1.trans_ne one_ne_zero)
  have contR : ContinuousOn ratio (directions A) := (cont p hp s).continuousOn.div
    (cont p hp _).continuousOn (fun x h => (positive _ _ (ne x h)).ne')
  have upper : ∃ r : ℝ, 0 < r ∧ r < 1/2 ∧ ∀ x ∈ directions A, ratio x ≤ r := by
    rcases (directions A).eq_empty_or_nonempty with e|n
    · exact ⟨1/4,by norm_num,by norm_num,by simp [e]⟩
    obtain ⟨x,h,u⟩ := (compactDirections A).exists_isMaxOn n contR
    have bound : ratio x < 1/2 := by
      apply (div_lt_iff₀ (positive _ _ (ne x h))).mpr
      linarith [a x h.2 (ne x h) s b]
    exact ⟨max (1/4) (ratio x),lt_of_lt_of_le (by norm_num) (le_max_left _ _),
      max_lt (by norm_num) bound,fun y h => (u h).trans (le_max_right _ _)⟩
  obtain ⟨r,rp,rh,u⟩ := upper
  refine ⟨r,rp,rh,?_⟩
  intro y z
  by_cases hy : y = 0
  · simp [hy,mass,Real.zero_rpow hp.ne']
  have pos := norm_pos_iff.mpr hy
  have d : ‖y‖⁻¹ • y ∈ directions A := by
    change ‖‖y‖⁻¹ • y‖ = 1 ∧ A _ = 0
    simp [norm_smul,abs_of_pos pos,inv_mul_cancel₀ pos.ne',z]
  have l := (div_le_iff₀ (positive p _ (ne _ d))).mp (u _ d)
  rw [homogeneous,homogeneous,mul_left_comm r] at l
  exact le_of_mul_le_mul_left l (Real.rpow_pos_of_pos (abs_pos.mpr (inv_pos.mpr pos).ne') _)

theorem uniform (hp : 0 < p) : half A k p → budget A k p := by
  intro a
  let S := (Finset.univ : Finset (Finset I)).filter (fun s => s.card ≤ k)
  have part (T : Finset (Finset I)) (e : T ⊆ S) :
      ∃ r : ℝ, 0 < r ∧ r < 1/2 ∧ ∀ x, A x = 0 → ∀ s ∈ T,
        mass p x s ≤ r * mass p x Finset.univ := by
    induction T using Finset.induction_on with
    | empty => exact ⟨1/4,by norm_num,by norm_num,by simp⟩
    | @insert s T _ ih =>
      have w := Finset.insert_subset_iff.mp e
      obtain ⟨r,rp,rh,u⟩ := ih w.2
      obtain ⟨t,tp,th,v⟩ := oneSet A k p hp a s (Finset.mem_filter.mp w.1).2
      refine ⟨max r t,lt_of_lt_of_le rp (le_max_left _ _),max_lt rh th,?_⟩
      intro x z i h
      rcases Finset.mem_insert.mp h with rfl|f
      · exact (v _ z).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (nonnegative _ _ _))
      · exact (u x z i f).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (nonnegative _ _ _))
  obtain ⟨r,rp,rh,u⟩ := part S (Finset.Subset.refl _)
  exact ⟨r,rp,rh,fun x z s b => u x z s (Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩)⟩

theorem safeRule : budget A k p → safe A k p := by
  rintro ⟨r,h,b,t⟩
  refine ⟨(1-r)/r,(one_lt_div h).mpr (by linarith),?_⟩
  intro x z s l
  rw [div_mul_eq_mul_div,div_le_iff₀ h]
  have q := t x z s l
  rw [← split p x s] at q
  linarith
end
end Capacity
