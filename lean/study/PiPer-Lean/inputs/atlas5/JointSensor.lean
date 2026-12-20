import JointLocal
open Finset LocalCert DualRepair RangeCert WeakSpark Sparse Orders Fused FibreTest
open scoped RealInnerProductSpace
namespace JointLocal
noncomputable section
abbrev X := Fin 3 → ℝ
abbrev H := EuclideanSpace ℝ (Fin 2)
def y : X := ![0,1,0]
theorem sy : supp y = {1} := by ext i;fin_cases i <;> simp [supp,y]
theorem hy : (supp y).card ≤ 1 := by simp [sy]
variable (c d : ℝ)
def readout : X →ₗ[ℝ] H where
  toFun x := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x 0 - c * x 2,d*(x 1-x 2)]
  map_add' x z := by ext i;fin_cases i <;> simp <;> ring
  map_smul' a x := by ext i;fin_cases i <;> simp <;> ring
def M := (readout c d).toContinuousLinearMap

theorem vanishes (hd : d ≠ 0) (x : X) : M c d x = 0 ↔ GaugeModel.A c 1 x = 0 := by
  change readout _ _ x = 0 ↔ GaugeModel.design _ _ x = (0,0)
  simp [readout,GaugeModel.design,Prod.mk.injEq]
  constructor
  · intro h
    have u := congrArg (fun z : H => z 0) h
    have v := congrArg (fun z : H => z 1) h
    simp [hd] at u v
    exact ⟨u,v⟩
  · rintro ⟨h,g⟩
    ext i;fin_cases i <;> simp [h,g]
theorem same (hd : d ≠ 0) (x z : X) :
    M c d x = M c d z ↔ GaugeModel.A c 1 x = GaugeModel.A c 1 z := by
  simpa [map_sub,sub_eq_zero] using vanishes c d hd (x-z)
theorem full (hd : d ≠ 0) (hc : 1 ≤ c) : rsp (M c d) 1 ↔ c < 1+1 := by
  rw [← GaugeModel.strictBound c 1 hc zero_le_one le_rfl,← RangeCert.rangeIff,← RangeCert.rangeIff]
  simp only [SmallP.null,vanishes c d hd]
theorem weak (hd : d ≠ 0) (hc : 1 ≤ c) : optimal (M c d) 1 ↔ c ≤ 1+1 := by
  have e : optimal (M c d) 1 ↔ optimal (GaugeModel.A c 1) 1 := by
    simp only [RangeCert.optimal,same c d hd]
  rw [e,← RangeCert.weak,GaugeModel.threshold c 1 hc zero_le_one le_rfl _ zero_le_one,one_mul]
theorem inject (hd : d ≠ 0) (hc : 1 ≤ c) : SmallP.injective (M c d) 1 := by
  have a := (GaugeModel.identify c 1 hc zero_le_one).mpr zero_lt_one
  intro x z u v w
  exact a x z u v ((same c d hd x z).mp w)
theorem target (hd : d ≠ 0) (hc : 0 < c) : strictDual (M c d) y := by
  rw [← LocalCert.fixed,FibreTest.strict]
  intro h eq ne
  have z := (vanishes c d hd h).mp eq
  have nz := GaugeModel.last c 1 h z ne
  have p : 0 < |h 2| * |c| := mul_pos (abs_pos.mpr nz) (abs_pos.mpr hc.ne')
  have e := GaugeModel.form c 1 h z
  rw [e]
  norm_num [slope,outside,y,Fused.sign,Fin.sum_univ_succ,GaugeModel.v,abs_mul]
  linarith
end
end JointLocal
