import TopP
namespace Capacity
noncomputable section
open SmallP
-- Tuning the exponent on a single fixed measurement. Every invisible direction is t · (4,1,1).
abbrev Domain := Fin 3 → ℝ
def design : Domain →ₗ[ℝ] ℝ × ℝ where
  toFun x := (x 0-4*x 2, x 1-x 2)
  map_add' := by intros;ext <;> simp <;> ring
  map_smul' := by intros;ext <;> simp <;> ring
def sensor := design.toContinuousLinearMap
def v : Domain := fun i => if i = 0 then 4 else 1
theorem vanishes : sensor v = 0 := by
  change design v = 0
  ext <;> norm_num [design,v,show (2:Fin 3)≠0 by decide]
theorem form (x : Domain) (e : sensor x = 0) : x = x 2 • v := by
  change (x 0-4*x 2,x 1-x 2) = ((0:ℝ),0) at e
  rw [Prod.mk.injEq,sub_eq_zero,sub_eq_zero] at e
  ext i
  fin_cases i <;> simp [v,e.1,e.2,mul_comm]

theorem powerCut (p : ℝ) (hp : 0 < p) :
    null sensor 1 p ↔ (4:ℝ)^p < 2 := by
  rw [halfRule]
  have sum : mass p v Finset.univ = 4^p+1+1 := by
    norm_num [mass,Fin.sum_univ_succ,v];ring
  constructor
  · intro a
    have e : v ≠ 0 := by intro b;have := congrFun b 2;norm_num [v,show (2:Fin 3)≠0 by decide] at this
    have t := a v vanishes e {0} (by simp)
    rw [sum] at t
    have w : mass p v {0} = 4^p := by norm_num [mass,v]
    linarith
  intro cut x z e s c
  have nz : x 2 ≠ 0 := fun q => e ((form x z).trans (by rw [q,zero_smul]))
  have b : mass p v s ≤ 4^p := by
    have large : Hard.largest v {0} := by
      intro i hi j _
      rw [Finset.mem_singleton.mp hi]
      fin_cases j <;> norm_num [v]
    have r := selection p hp v {0} large s (by simpa using c)
    simpa [mass,v] using r
  rw [form x z,homogeneous,homogeneous,sum,mul_left_comm]
  exact mul_lt_mul_of_pos_left (by linarith) (Real.rpow_pos_of_pos (abs_pos.mpr nz) _)

theorem exponent (p : ℝ) (hp : 0 < p) (p1 : p ≤ 1) :
    exactQ sensor 1 p ↔ p < 1/2 := by
  rw [← normRule _ _ hp,nullClassification _ _ hp p1,powerCut p hp]
  have e : (4:ℝ)^(1/2:ℝ) = 2 := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)
  exact (show (4:ℝ)^p < 2 ↔ (4:ℝ)^p < 4^(1/2:ℝ) by rw [e]).trans (Real.rpow_lt_rpow_left_iff (by norm_num : (1:ℝ)<4))
theorem separation : exactQ sensor 1 (1/3) ∧ ¬ exactQ sensor 1 (1/2) ∧ injective sensor 1 := by
  have low := (exponent (1/3) (by norm_num) (by norm_num)).mpr (by norm_num)
  refine ⟨low,?_,returnRule _ _ ((normRule _ _ (by norm_num : 0 < (1:ℝ)/3)).mpr low)⟩
  rw [exponent _ (by norm_num) (by norm_num)]
  exact lt_irrefl _
end
end Capacity
