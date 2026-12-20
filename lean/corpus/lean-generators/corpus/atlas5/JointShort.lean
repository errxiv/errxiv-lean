import JointTie
open Finset LocalCert DualRepair RangeCert WeakSpark Sparse Orders Noisy FibreTest Fused
open scoped RealInnerProductSpace
namespace CompleteEight
noncomputable section
namespace Short
abbrev X := Fin 3 → ℝ
abbrev H := EuclideanSpace ℝ (Fin 2)
def x : X := ![1,0,0]
variable (c : ℝ)
def readout : X →ₗ[ℝ] H where
  toFun u := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![(u 0-c*u 1)/2,(u 0-c*u 2)/2]
  map_add' u v := by ext i;fin_cases i <;> simp <;> ring
  map_smul' a u := by ext i;fin_cases i <;> simp <;> ring
def B := (readout c).toContinuousLinearMap
theorem members : supp x = {0} := by ext i;fin_cases i <;> simp [x,supp]
theorem small : (supp x).card ≤ 1 := by rw [members];decide
theorem zero (p : 0 < c) (u : X) : B c u = 0 ↔ JointLocal.M c 1 u = 0 := by
  rw [JointLocal.vanishes c 1 one_ne_zero]
  change readout c u = 0 ↔ GaugeModel.design c 1 u = (0,0)
  simp only [GaugeModel.design,LinearMap.coe_mk,AddHom.coe_mk,Prod.mk.injEq,one_mul]
  constructor
  · intro h
    have f : (u 0-c*u 1)/2 = 0 := congrArg (fun v : H => v 0) h
    have g : (u 0-c*u 2)/2 = 0 := congrArg (fun v : H => v 1) h
    exact ⟨by linarith,by apply sub_eq_zero.mpr;apply mul_left_cancel₀ p.ne';linarith⟩
  · rintro ⟨a,b⟩
    ext i
    fin_cases i
    · change (u 0-c*u 1)/2 = 0
      rw [sub_eq_zero.mp b];linarith
    · change (u 0-c*u 2)/2 = 0
      linarith

theorem inj (p : 1 ≤ c) : SmallP.injective (B c) 1 := by
  rw [← SmallP.sparkRule]
  intro u h
  exact (SmallP.sparkRule _ _).mpr (JointLocal.inject c 1 one_ne_zero p) u
     ((zero c (by linarith) u).mp h)
theorem allweak : optimal (B 2) 1 := by
  rw [← RangeCert.weak]
  intro u h
  exact (RangeCert.weak _ _).mpr ((JointLocal.weak 2 1 one_ne_zero (by norm_num)).mpr
    (by norm_num)) u ((zero 2 (by norm_num) u).mp h)
theorem fails : ¬ strictDual (B 2) x := by
  let h : X := ![2,1,1]
  have v : B 2 h = 0 := by ext i;fin_cases i <;> norm_num [B,readout,h,show (![2,1,1]:X) 2 = 1 by rfl]
  rintro ⟨_,q,_,a,b⟩
  have t := LocalCert.reduce _ _ _ b _ v
  norm_num [slope,outside,x,h,Fused.sign,Fin.sum_univ_succ] at t
  linarith
theorem lost : ¬ dual (B 3) x 1 := by
  let h : X := ![3,1,1]
  have v : B 3 h = 0 := by ext i;fin_cases i <;> norm_num [B,readout,h,show (![3,1,1]:X) 2 = 1 by rfl]
  intro b
  have t := LocalCert.reduce _ _ _ b _ v
  norm_num [slope,outside,x,h,Fused.sign,Fin.sum_univ_succ] at t

theorem gram (p : 0 ≤ c) (u : c ≤ 4) : good (B c) x := by
  have e : ⟪a (B c) 0,a (B c) 0⟫ = 1/2 := by
    norm_num [a,B,readout,basis,Pi.single_apply,PiLp.inner_apply,Fin.sum_univ_two,show (2:Fin 3) ≠ 0 by decide]
  constructor
  · intro w
    refine ⟨fun i => 2*w i,?_,?_⟩
    · intro i hi
      rw [members,mem_singleton] at hi
      subst i
      simp only [members,W,sum_singleton,real_inner_smul_right,e]
      ring
    · simp [members,norm2,E,Real.sqrt_sq_eq_abs,abs_mul]
  · intro i hi
    rw [members,mem_singleton] at hi
    have k : |⟪a (B c) i,a (B c) 0⟫| ≤ 1 := by
      rw [abs_le]
      fin_cases i <;> norm_num [a,B,readout,basis,Pi.single_apply,PiLp.inner_apply,Fin.sum_univ_two,
       show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide,show (0:Fin 3) ≠ 2 by decide,
       show (1:Fin 3) ≠ 2 by decide,show (⟨2,by decide⟩:Fin 3)=2 by rfl] at *
      all_goals constructor <;> linarith
    simpa only [members,norm2,E,sum_singleton,Real.sqrt_sq_eq_abs] using k
end Short
end
end CompleteEight
