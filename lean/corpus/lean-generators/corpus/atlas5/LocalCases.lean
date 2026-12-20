import DualRepair
open Finset LocalCert DualRepair RangeCert Fused Sparse Orders Noisy FibreTest
open scoped RealInnerProductSpace
namespace LocalCases
noncomputable section
abbrev X := Fin 2 → ℝ
abbrev Sensor := X →L[ℝ] ℝ
def design (a b : ℝ) : X →ₗ[ℝ] ℝ where
  toFun x := a*x 0+b*x 1
  map_add' x y := by simp; ring
  map_smul' c x := by simp;ring
def L (d b : ℝ) : Sensor := (design d b).toContinuousLinearMap
def e : X := ![1,0]
def both : X := ![1,1]
theorem se : supp e = {0} := by ext i;fin_cases i <;> simp [supp,e]
theorem sb : supp both = univ := by ext i;fin_cases i <;> simp [supp,both]
variable (d b : ℝ)
theorem at0 : a (L d b) 0 = d := by simp [a,L,design,basis,Pi.single_apply]
theorem at1 : a (L d b) 1 = b := by simp [a,L,design,basis,Pi.single_apply]
theorem coord (h : X) : norm2 (supp e) h = |h 0| := by
  rw [se];simp [norm2,E,Real.sqrt_sq_eq_abs]
theorem gram (hd : 1/2 ≤ d^2) (c : |d*b| ≤ 1) : good (L d b) e := by
  have p : 0 < d^2 := by linarith
  have nd : d ≠ 0 := by intro a;rw [a] at p;norm_num at p
  constructor
  · intro g
    refine ⟨fun i => g i / d^2,?_,?_⟩
    · intro i h
      rw [se,mem_singleton] at h
      subst i
      simp [W,se,at0]
      field_simp;ring
    · rw [coord,coord,abs_div,abs_of_pos p,div_le_iff₀ p]
      nlinarith [mul_le_mul_of_nonneg_right hd (abs_nonneg (g 0))]
  · intro i hi
    rw [coord,at0]
    fin_cases i
    · exact False.elim (hi (by simp [se]))
    · simpa [at1,mul_comm] using c
theorem poor (c : 1 < |d*b|) : ¬ good (L d b) e := by
  intro h
  have t := h.2 1 (by simp [se])
  rw [coord,at1,at0] at t
  exact (not_le.mpr c) (by simpa [mul_comm] using t)
theorem kernel : L d b ![b,-d] = 0 := by simp [L,design];ring

theorem uniqueSmall (p : 0 < d) (q : 0 ≤ b) (lt : b < d) :
    strictDual (L d b) e := by
  rw [← fixed,FibreTest.strict]
  intro h eq ne
  change d*h 0 + b*h 1 = 0 at eq
  have zero : h 1 ≠ 0 := by
    intro u
    have t := (mul_eq_zero.mp (by simpa [u] using eq : d*h 0=0)).resolve_left p.ne'
    apply ne
    funext i
    fin_cases i <;> simp [t,u]
  have a : d*|h 0| = b*|h 1| := by
    have f : d*h 0 = -(b*h 1) := by linarith
    simpa [abs_mul,abs_of_pos p,abs_of_nonneg q] using congrArg abs f
  have l : |h 0| < |h 1| := by
    apply lt_of_mul_lt_mul_left _ p.le
    rw [a]
    exact mul_lt_mul_of_pos_right lt (abs_pos.mpr zero)
  simpa [slope,outside,e,Fused.sign,Fin.sum_univ_two,not_lt_of_ge zero_le_one] using l
end
end LocalCases
