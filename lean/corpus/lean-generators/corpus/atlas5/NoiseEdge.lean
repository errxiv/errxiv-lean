import HalfNoise
open MeasureTheory Set Sparse
open scoped ENNReal
namespace NoiseEdge
noncomputable section
def coin : Measure ℝ := (2:ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2:ℝ≥0∞)⁻¹ • Measure.dirac 1
instance : IsProbabilityMeasure coin where
  measure_univ := by
    simp [coin,Measure.add_apply,Measure.smul_apply,ENNReal.inv_two_add_inv_two]

theorem chance (s : Set ℝ) (h : 0 ∈ s ∨ 1 ∈ s) : 1/2 ≤ coin.real s := by
  have g : (2:ℝ≥0∞)⁻¹ ≤ coin s := by
    rw [coin,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
    rcases h with a|a
    · rw [Measure.dirac_apply_of_mem a,mul_one]
      exact le_add_right le_rfl
    · rw [Measure.dirac_apply_of_mem a,mul_one]
      exact le_add_left le_rfl
  have := ENNReal.toReal_mono (measure_ne_top coin s) g
  norm_num [measureReal_def,one_div] at *
  exact this

abbrev X := Fin 2 → ℝ
def M : X →ₗ[ℝ] ℝ × ℝ where
  toFun x := (x 0+x 1,0)
  map_add' := by intros;ext <;> simp;ring
  map_smul' := by intros;ext <;> simp;ring
def A := M.toContinuousLinearMap
def z (a : ℝ) := ((0:ℝ),a)
def d (y : ℝ × ℝ) (i : Fin 2) := if y.2 = i.val then y.1 else 0

theorem decoder : Measurable d := by
  apply measurable_pi_lambda
  exact fun _ => Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
    measurable_fst measurable_const

theorem attain (x : X) (h : (supp x).card ≤ 1) :
    1/2 ≤ coin.real (Noise.event A z d 1 x) := by
  apply chance
  have one (a : ℝ) (e : d (A x + z a) = x) : a ∈ Noise.event A z d 1 x := by
    change ‖d (A x + z a) - x‖ < 1
    simp [e]
  by_cases u : x 1 = 0
  · left; apply one
    ext i
    change (if ((x 0+x 1, (0:ℝ)) + z 0).2 = i.val then ((x 0+x 1, (0:ℝ)) + z 0).1 else 0) = _
    fin_cases i <;> norm_num [z,u]
  · have v : x 0 = 0 := by
      by_contra r
      exact (not_lt_of_ge h) (Finset.one_lt_card.mpr
        ⟨0,(Sparse.mem x _).mpr r,1,(Sparse.mem x _).mpr u,by decide⟩)
    right; apply one
    ext i
    change (if ((x 0+x 1, (0:ℝ)) + z 1).2 = i.val then ((x 0+x 1, (0:ℝ)) + z 1).1 else 0) = _
    fin_cases i <;> norm_num [z,v]

theorem collision : ¬ SmallP.injective A 1 := by
  let x : X := fun i => if i = 0 then 1 else 0
  let y : X := fun i => if i = 1 then 1 else 0
  have hx : supp x = {0} := by ext; simp [Sparse.mem,x]
  have hy : supp y = {1} := by ext; simp [Sparse.mem,y]
  intro h
  have e := h x y (by simp [hx]) (by simp [hy]) (by
    change (x 0+x 1,(0:ℝ)) = (y 0+y 1,0)
    norm_num [x,y])
  have := congrFun e 0
  norm_num [x,y] at this

theorem sharp : Measurable z ∧ Measurable d ∧
    (∀ x : X, (supp x).card ≤ 1 → 1/2 ≤ coin.real (Noise.event A z d 1 x)) ∧
    ¬ Noise.majority A 1 coin z := by
  have m : Measurable z := measurable_const.prodMk measurable_id
  exact ⟨m,decoder,attain,fun h => collision (Noise.identify A 1 coin z m h)⟩
end
end NoiseEdge
