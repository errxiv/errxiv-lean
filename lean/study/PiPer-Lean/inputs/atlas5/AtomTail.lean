import ExactAtom
open MeasureTheory Finset
namespace ExactAtom
noncomputable section
variable {Ω E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (A : Ω → E →L[ℝ] F)
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
def event (t : ℝ) (x : E) := {i | t * ‖x‖^2 ≤ |error A i x|}
def bound := ∃ b : ℝ, 0 < b ∧ ∀ x : E, x ≠ 0 → ∀ t : ℝ, 0 < t → t ≤ 1 →
  μ.real (event A t x) ≤ Real.exp (-b*t^2)
def slack := ∀ x : E, x ≠ 0 → ∀ t : ℝ, 0 < t → t ≤ 1 → μ.real (event A t x) < 1
omit [IsProbabilityMeasure μ] in
theorem force : bound A μ → slack A μ := by
  rintro ⟨b,p,h⟩ x hx t ht t1
  refine (h x hx t ht t1).trans_lt (Real.exp_lt_one_iff.mpr ?_)
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr p) (sq_pos_of_pos ht)
theorem zero (b : ℝ) (hb : 0 < b) : Real.exp (-b*1^2) < μ.real (event A 1 0) := by
  have e : event A 1 0 = Set.univ := by ext i;simp [event,error]
  rw [e,measureReal_univ_eq_one,Real.exp_lt_one_iff]
  simpa using hb
theorem need [Fintype Ω] [Nonempty Ω] : slack A μ → point A := by
  intro h x
  obtain ⟨a,_,ha⟩ := univ.exists_min_image (fun i => |error A i x|) univ_nonempty
  by_cases e : error A a x = 0
  · exact ⟨a,e⟩
  have hx : x ≠ 0 := by rintro rfl;simp [error] at e
  have p := sq_pos_of_pos (norm_pos_iff.mpr hx)
  let t := min 1 (|error A a x|/‖x‖^2)
  have ht : 0 < t := lt_min one_pos (div_pos (abs_pos.mpr e) p)
  have z : event A t x = Set.univ := by
    apply Set.eq_univ_of_forall
    intro i
    exact ((le_div_iff₀ p).mp (min_le_right _ _)).trans (ha i (mem_univ i))
  have b := h x hx t ht (min_le_left _ _)
  rw [z,measureReal_univ_eq_one] at b
  exact (lt_irrefl _ b).elim
theorem uniform [MeasurableSingletonClass Ω] (mass : ∀ i, 0 < μ.real {i}) :
    common A → bound A μ := by
  rintro ⟨i,h⟩
  refine ⟨μ.real {i},mass i,fun x hx t ht ht1 => ?_⟩
  have v : event A t x ⊆ ({i} : Set Ω)ᶜ := by
    intro j hj eq
    change j = i at eq
    subst j
    change t * ‖x‖^2 ≤ |error A i x| at hj
    rw [h,abs_zero] at hj
    exact (not_lt_of_ge hj) (mul_pos ht (sq_pos_of_pos (norm_pos_iff.mpr hx)))
  have z := measureReal_mono (μ := μ) v
  rw [measureReal_compl (measurableSet_singleton _),measureReal_univ_eq_one] at z
  exact z.trans ((show 1 - μ.real {i} ≤ -μ.real {i}*t^2 + 1 by
    nlinarith [mul_le_mul_of_nonneg_left (show t^2 ≤ 1 by nlinarith) (mass i).le]).trans (Real.add_one_le_exp _))
theorem iff_common [Fintype Ω] [Nonempty Ω] [MeasurableSingletonClass Ω] (mass : ∀ i, 0 < μ.real {i}) :
    bound A μ ↔ common A := ⟨fun h => (collapse A).mp (need A μ (force A μ h)),uniform A μ mass⟩
theorem impossible [Fintype Ω] [Nonempty Ω] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (lt : Module.finrank ℝ F < Module.finrank ℝ E) :
    ¬ bound A μ := fun h => (not_le.mpr lt) (rank A ((collapse A).mp (need A μ (force A μ h))))
theorem signPair (u v : Ω → ℝ) (hu : ∀ i, (u i)^2 = 1) (hv : ∀ i, (v i)^2 = 1)
    (b : ℝ) (p : 0 < b) :
    Real.exp (-b * (1/2)^2) < μ.real {i | (1/2:ℝ)*2 < |(u i+v i)^2-2|} := by
  have e : {i | (1/2:ℝ)*2 < |(u i+v i)^2-2|} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro i
    change (1/2:ℝ)*2 < |(u i+v i)^2-2|
    have h : ((u i+v i)^2-2)^2 = 4 := by
      rw [show (u i+v i)^2-2=2*u i*v i by nlinarith [hu i,hv i],mul_pow,mul_pow,hu,hv]
      norm_num
    nlinarith [abs_nonneg ((u i+v i)^2-2),sq_abs ((u i+v i)^2-2)]
  rw [e,measureReal_univ_eq_one,Real.exp_lt_one_iff]
  linarith
theorem repair (p b t : ℝ) (h : p ≤ 2 * Real.exp (-b*t^2))
    (ht : 2 * Real.log 2 ≤ b*t^2) : p ≤ Real.exp (-(b/2)*t^2) := by
  apply h.trans
  calc
    _ = Real.exp (Real.log 2 + -b*t^2) := by rw [Real.exp_add,Real.exp_log (by norm_num)]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
end
end ExactAtom
