import MeshMoment
import Scaling
open MeasureTheory Set Filter TopologicalSpace
namespace Noise
noncomputable section
variable {Ω E F : Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

omit [NormedSpace ℝ F] in
theorem tight (z : Ω → F) (p : ℝ) (hp : p < 1) :
    ∃ R : ℝ, 0 < R ∧ p < μ.real {a | ‖z a‖ < R} := by
  let s := fun n : ℕ => {a | ‖z a‖ < (n:ℝ)}
  have h : Monotone s := fun i j e a h' => lt_of_lt_of_le (show ‖z a‖ < (i:ℝ) from h') (Nat.cast_le.mpr e : (i:ℝ) ≤ j)
  have f := tendsto_measure_iUnion_atTop (μ:=μ) h
  have u : ⋃ n, s n = univ := eq_univ_of_forall fun a =>
    mem_iUnion.mpr (exists_nat_gt ‖z a‖)
  rw [u,measure_univ] at f
  have b := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp f
  rw [ENNReal.toReal_one] at b
  obtain ⟨n,q⟩ := (b.eventually_const_lt hp).exists
  exact ⟨n+1,by positivity,lt_of_lt_of_le q (measureReal_mono (fun a h' =>
    lt_trans h' (lt_add_one (n:ℝ))))⟩

omit [NormedSpace ℝ E] in
theorem overlap (s t : Set Ω) (m : MeasurableSet t)
    (a : 1/2 < μ.real s) (b : 1/2 < μ.real t) : ∃ w, w ∈ s ∧ w ∈ t := by
  by_contra! e
  have z : Disjoint s t := Set.disjoint_left.mpr fun i => e i
  have r : μ.real (s ∪ t) ≤ 1 := measureReal_le_one
  rw [measureReal_union z m] at r
  linarith

variable [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
  [MeasurableSpace E] (A : E →L[ℝ] F)
theorem chooseApprox (S : Set E) (h : S.Nonempty) :
    ∃ d : F → E, Measurable d ∧ ∀ y, d y ∈ S ∧
      ∀ x ∈ S, dist y (A (d y)) ≤ dist y (A x) + 2 := by
  classical
  let U := A '' S
  haveI : Nonempty U := (h.image A).to_subtype
  let w := denseSeq U
  have v (i : ℕ) : ∃ x ∈ S, A x = (w i).val := (w i).property
  choose c hc eq using v
  let r := fun i : ℕ => fun y => dist y (w i).val
  have m (i) : Measurable (r i) := measurable_id.dist measurable_const
  let test := fun y i => r i y < (⨅ j, r j y) + 1
  have every (y) : ∃ i, test y i := exists_lt_of_ciInf_lt (lt_add_one _)
  have meas (i) : MeasurableSet {y | test y i} :=
    measurableSet_lt (m i) ((Measurable.iInf m).add_const _)
  have idx : Measurable (fun y => Nat.find (every y)) := measurable_find every meas
  refine ⟨fun y => c (Nat.find (every y)),(measurable_of_countable c).comp idx,
    fun y => ⟨hc _,?_⟩⟩
  intro x hx
  obtain ⟨j,b⟩ := (denseRange_denseSeq U).exists_dist_lt ⟨A x,⟨x,hx,rfl⟩⟩ zero_lt_one
  change dist (A x) (w j).val < 1 at b
  have l : BddBelow (range (fun i => r i y)) :=
    ⟨0,by rintro _ ⟨i,rfl⟩;exact dist_nonneg⟩
  have le := ciInf_le l j
  have o : r (Nat.find (every y)) y < (⨅ i, r i y)+1 := Nat.find_spec (every y)
  rw [eq]
  unfold r at *
  linarith [dist_triangle y (A x) (w j).val]
end
end Noise
