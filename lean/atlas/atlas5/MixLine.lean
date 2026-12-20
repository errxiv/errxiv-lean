import Mixing
open MeasureTheory Set
namespace Mixing
noncomputable section
abbrev Plane := Fin 2 → ℝ
def line (t : ℝ) : Plane := fun i => if i = 0 then 1 else t
theorem measurableLine : Measurable line := by
  apply measurable_pi_lambda
  intro i
  fin_cases i <;> simp [line]; exact measurable_id

theorem coeff (f : Plane →ₗ[ℝ] ℝ) (x : Plane) :
    f x = x 0 * f (Pi.single 0 1) + x 1 * f (Pi.single 1 1) := by
  have e : x = x 0 • (Pi.single 0 1 : Plane) + x 1 • (Pi.single 1 1 : Plane) := by
    ext i; fin_cases i <;> norm_num [Pi.single_apply]
  calc
    _ = f (x 0 • (Pi.single 0 1 : Plane) + x 1 • (Pi.single 1 1 : Plane)) := congrArg f e
    _ = _ := by simp

variable (μ : Measure ℝ)
theorem slope [NoAtoms μ] : linear (μ.map line) := by
  intro f n
  rw [ae_iff]
  simp only [not_not]
  rw [Measure.map_apply measurableLine (measurableSet_eq_fun
    f.continuous_of_finiteDimensional.measurable measurable_const)]
  let a := f (Pi.single 0 1)
  let b := f (Pi.single 1 1)
  apply measure_mono_null (t:={-a/b}) _ (measure_singleton _)
  intro t h
  change f (line t) = 0 at h
  rw [coeff] at h
  have q : a+t*b = 0 := by simpa [line,a,b] using h
  have p : b ≠ 0 := by
    intro z
    have u : a = 0 := by simpa [z] using q
    apply n
    apply LinearMap.ext
    intro x
    rw [coeff]
    change x 0*a + x 1*b = 0
    simp [z,u]
  exact (eq_div_iff p).mpr (by linarith)

theorem singular [IsProbabilityMeasure μ] (ν : Measure Plane) [ν.IsAddHaarMeasure] :
    ¬ μ.map line ≪ ν := by
  let S := {x : Plane | x 0 = 1}
  let p : Plane →ₗ[ℝ] ℝ := LinearMap.proj 0
  have n : LinearMap.ker p ≠ ⊤ := by
    intro e
    have u := LinearMap.ker_eq_top.mp e
    have b : p (line 0) = 0 := by rw [u];rfl
    norm_num [p,line] at b
  have q : S = (fun x : Plane => -(line 0)+x) ⁻¹' (LinearMap.ker p : Set Plane) := by
    ext x
    change x 0 = 1 ↔ -(line 0 0) + x 0 = 0
    norm_num [line]
    constructor <;> intro h <;> linarith
  have z : ν S = 0 := by rw [q,measure_preimage_add,ν.addHaar_submodule _ n]
  intro h
  have u := h z
  have m : MeasurableSet S := measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
  rw [Measure.map_apply measurableLine m,show line ⁻¹' S = univ from
    eq_univ_of_forall (fun i => by simp [S,line]),measure_univ] at u
  exact one_ne_zero u
end
end Mixing
