import TightNoise
open MeasureTheory Set Sparse
namespace Noise
noncomputable section
variable {I F Ω : Type} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  [SecondCountableTopology F] [MeasurableSpace Ω]
  (A : (I → ℝ) →L[ℝ] F) (k : ℕ) (μ : Measure Ω) [IsProbabilityMeasure μ] (z : Ω → F)

def fit := ∃ d : F → (I → ℝ), Measurable d ∧ ∃ c : ℝ, 0 < c ∧
  ∀ x, (supp x).card ≤ k → ∀ v : F, ‖d (A x + v) - x‖ ≤ c * (‖v‖+1)
def event (d : F → (I → ℝ)) (R : ℝ) (x : I → ℝ) :=
  {a | ‖d (A x + z a) - x‖ < R}
def every := ∃ d : F → (I → ℝ), Measurable d ∧
  ∀ p : ℝ, p < 1 → ∃ R : ℝ, 0 < R ∧ ∀ x, (supp x).card ≤ k → p < μ.real (event A z d R x)
def majority := ∃ d : F → (I → ℝ), Measurable d ∧
  ∃ R : ℝ, 0 < R ∧ ∀ x, (supp x).card ≤ k → 1/2 < μ.real (event A z d R x)

theorem solve (h : SmallP.injective A k) : fit A k := by
  obtain ⟨l,_,p,_,b⟩ := Scaling.fromKernel A k ((SmallP.sparkRule A k).mpr h)
  let S := {x : I → ℝ | (supp x).card ≤ k}
  have hz : S.Nonempty := by
    refine ⟨0,?_⟩
    have e : supp (0 : I → ℝ) = ∅ := by ext; simp [Sparse.mem]
    change (supp (0 : I → ℝ)).card ≤ k
    simp [e]
  obtain ⟨d,md,r⟩ := chooseApprox A S hz
  refine ⟨d,md,2/l,by positivity,?_⟩
  intro x hx v
  let y := A x + v
  have a : (supp (d y)).card ≤ k := (r y).1
  have sb : supp (d y-x) ⊆ supp (d y) ∪ supp x := by
    intro i hi
    by_contra e
    simp only [Finset.mem_union,Sparse.mem,not_or,not_not] at e
    exact (Sparse.mem _ i).mp hi (by simp [e.1,e.2])
  have t := (Finset.card_le_card sb).trans (Finset.card_union_le _ _)
  have lo := (b (d y-x) (by omega)).1
  have sm : ‖d y-x‖ ≤ Scaling.size (d y-x) :=
    (pi_norm_le_iff_of_nonneg (Noisy.nonneg _ _)).mpr (fun i => Scaling.oneEntry _ i)
  have upper := (r y).2 x hx
  have eq : dist y (A x) = ‖v‖ := by rw [show y = A x + v from rfl,add_comm,dist_add_self_left]
  have tri := dist_triangle (A (d y)) y (A x)
  rw [dist_comm _ y,eq] at tri
  rw [eq] at upper
  rw [map_sub,← dist_eq_norm] at lo
  change ‖d y-x‖ ≤ 2/l * (‖v‖+1)
  rw [div_mul_eq_mul_div,le_div_iff₀ p]
  linarith [mul_le_mul_of_nonneg_left sm p.le]

omit [DecidableEq I] [BorelSpace F] [SecondCountableTopology F] in
theorem uniform (h : fit A k) : every A k μ z := by
  obtain ⟨d,md,c,pc,bd⟩ := h
  refine ⟨d,md,fun p hp => ?_⟩
  obtain ⟨r,pr,t⟩ := tight μ z p hp
  refine ⟨c*(r+1),by positivity,fun x hx => t.trans_le (measureReal_mono ?_)⟩
  intro a ha
  exact (bd x hx (z a)).trans_lt (mul_lt_mul_of_pos_left (add_lt_add_right (show ‖z a‖ < r from ha) 1) pc)

omit [DecidableEq I] [BorelSpace F] [SecondCountableTopology F] [IsProbabilityMeasure μ] in
theorem half (h : every A k μ z) : majority A k μ z := by
  obtain ⟨d,m,b⟩ := h
  exact ⟨d,m,b _ (by norm_num : (1:ℝ)/2 < 1)⟩

omit [DecidableEq I] in
theorem scaled (x : I → ℝ) (t : ℝ) : (supp (t • x)).card ≤ (supp x).card := by
  apply Finset.card_le_card
  intro i a
  apply (Sparse.mem _ _).mpr
  intro h
  exact (Sparse.mem _ _).mp a (by simp [h])

omit [DecidableEq I] [SecondCountableTopology F] in
theorem identify (mz : Measurable z) (h : majority A k μ z) : SmallP.injective A k := by
  obtain ⟨d,md,R,p,r⟩ := h
  intro x y hx hy e
  change A x = A y at e
  by_contra u
  have pos := norm_pos_iff.mpr (sub_ne_zero.mpr u)
  let t := 2*R/‖x-y‖
  have pt : 0 < t := by unfold t;positivity
  have m : MeasurableSet (event A z d R (t • y)) :=
    measurableSet_lt (((md.comp (mz.const_add _)).sub measurable_const).norm) measurable_const
  obtain ⟨a,q,s⟩ := overlap μ _ _ m (r _ ((scaled x t).trans hx)) (r _ ((scaled y t).trans hy))
  change ‖d (A (t • x) + z a)-t • x‖ < R at q
  change ‖d (A (t • y) + z a)-t • y‖ < R at s
  rw [show A (t • x) = A (t • y) by rw [map_smul,map_smul,e],norm_sub_rev] at q
  have v := norm_sub_le_norm_sub_add_norm_sub (t • x) (d (A (t • y)+z a)) (t • y)
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos pt,show t*‖x-y‖ = 2*R from div_mul_cancel₀ _ pos.ne'] at v
  linarith
end
end Noise
