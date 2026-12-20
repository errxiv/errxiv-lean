import JointLift
open Finset LocalCert DualRepair RangeCert WeakSpark Sparse Orders Noisy FibreTest Fused
open scoped RealInnerProductSpace
namespace CompleteEight
noncomputable section
namespace Long
abbrev X := Fin 5 → ℝ
abbrev H := EuclideanSpace ℝ (Fin 4)
def x : X := ![1,1,0,0,0]
def h : X := ![10,-6,1,1,1]
def readout : X →ₗ[ℝ] H where
  toFun u := (WithLp.equiv 2 (Fin 4 → ℝ)).symm
    ![u 1 + (3/5)*u 0,u 2-u 0/10,u 3-u 0/10,u 4-u 0/10]
  map_add' u v := by ext i;fin_cases i <;> simp <;> ring
  map_smul' a u := by ext i;fin_cases i <;> simp <;> ring
def B := readout.toContinuousLinearMap
theorem members : supp x = {0,1} := by ext i;fin_cases i <;> simp [x,supp]
theorem small : (supp x).card ≤ 2 := by rw [members];decide
theorem injective : SmallP.injective B 2 := by
  rw [← SmallP.sparkRule]
  intro u e p
  change readout u = 0 at e
  have z (i : Fin 4) := congrArg (fun v : H => v i) e
  have a : u 1 + 3/5*u 0 = 0 := z 0
  have b : u 2 - u 0/10 = 0 := z 1
  have c : u 3 - u 0/10 = 0 := z 2
  have d : u 4 - u 0/10 = 0 := z 3
  have t : u 0 ≠ 0 := by
    intro j
    apply p
    ext i;fin_cases i <;> simp only [Pi.zero_apply] <;> norm_num <;> linarith!
  have r : supp u = univ := by
    ext i
    rw [Sparse.mem,iff_true_intro (mem_univ i),iff_true]
    intro v
    apply t
    fin_cases i <;> norm_num at v <;> linarith!
  rw [r]
  decide
theorem lost : ¬ dual B x 1 := by
  have z : B h = 0 := by ext i;fin_cases i <;> norm_num [h,B,readout,show (![10,-6,1,1,1] : X) 2 = 1 by rfl,show (![10,-6,1,1,1] : X) 3 = 1 by rfl,show (![10,-6,1,1,1] : X) 4 = 1 by rfl]
  intro w
  have t := LocalCert.reduce B x 1 w h z
  norm_num [slope,outside,x,h,Fused.sign,Fin.sum_univ_succ] at t
def row : H →ₗ[ℝ] ℝ where
  toFun y := y 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem approx : approximate B x := by
  refine ⟨2/5,0,by norm_num,le_rfl,by norm_num,row,?_,?_⟩
  · rw [members,norm2,Real.sqrt_le_iff]
    norm_num [E,x,Fused.sign,row,a,B,readout,basis,Pi.single_apply]
  · intro i hi
    rw [members] at hi
    fin_cases i <;> norm_num [row,a,B,readout,basis,Pi.single_apply] at *
end Long
end
end CompleteEight
