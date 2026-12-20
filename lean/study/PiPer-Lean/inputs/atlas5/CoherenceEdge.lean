import SparkCases
import MetricCases
open scoped RealInnerProductSpace
open RangeCert MetricCases Finset
namespace CohEdge
noncomputable section
variable {I H : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (A : (I → ℝ) →L[ℝ] H) (μ : ℝ)
def unit := ∀ i, ⟪A (basis i),A (basis i)⟫ = 1
def coh := ∀ i j, i ≠ j → |⟪A (basis i),A (basis j)⟫| ≤ μ

theorem one (u : unit A) (v : coh A μ) (x : I → ℝ) (z : A x = 0) (i : I) :
    (1+μ)*|x i| ≤ μ * cost x univ := by
  have d : ∑ j, x j • basis j = x := by ext l;simp [basis,sum_apply,Pi.single_apply]
  let b := fun j => x j * ⟪A (basis i),A (basis j)⟫
  have s : ∑ j, b j = 0 := by
    have h := congrArg (fun y => ⟪A (basis i),y⟫) (congrArg A d)
    simpa only [map_sum,map_smul,z,inner_sum,real_inner_smul_right,inner_zero_right] using h
  have e : ∑ j ∈ univ.erase i,b j = -x i := by
    have t := sum_erase_add _ b (mem_univ i)
    rw [s,show b i = x i by simp [b,u i]] at t
    linarith
  have t : |∑ j ∈ univ.erase i,b j| ≤ ∑ j ∈ univ.erase i, μ*|x j| := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro j hj
    rw [show b j = _ from rfl,abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (v i j (Ne.symm (mem_erase.mp hj).1)) (abs_nonneg _)
  rw [e,abs_neg] at t
  have h := sum_erase_add univ (fun j => μ*|x j|) (mem_univ i)
  simp only [← mul_sum] at h t
  unfold cost
  linarith

theorem share (u : unit A) (v : coh A μ) (x : I → ℝ) (z : A x = 0) (s : Finset I) :
    (1+μ)*cost x s ≤ (s.card:ℝ)*μ*cost x univ := by
  have t := sum_le_sum (s:=s) (fun i _ => one A μ u v x z i)
  rw [sum_const,nsmul_eq_mul,← mul_sum] at t
  unfold cost at t ⊢
  linarith

theorem threshold (u : unit A) (v : coh A μ) (p : 0 ≤ μ) (k : ℕ)
    (h : 2*(k:ℝ)*μ < 1+μ) : rsp A k := by
  apply (rangeIff A k).mp
  apply (Capacity.halfRule _ _ _).mpr
  intro x z ne s b
  rw [massCost,massCost]
  have t := share A μ u v x z s
  have a : (s.card:ℝ) ≤ k := by exact_mod_cast b
  have y : 0 < cost x univ := by rw [← massCost];exact Capacity.positive 1 x ne
  have f : 2*(s.card:ℝ)*μ < 1+μ := by nlinarith
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1+μ by linarith)
  linarith [mul_lt_mul_of_pos_right f y]

theorem endpoint (u : unit A) (v : coh A μ) (p : 0 ≤ μ) (k : ℕ)
    (h : 2*(k:ℝ)*μ ≤ 1+μ) : optimal A k := by
  apply (weak A k).mp
  intro x z s b
  have t := share A μ u v x z s
  have a : (s.card:ℝ) ≤ k := by exact_mod_cast b
  have y : 0 ≤ cost x univ := sum_nonneg fun i _ => abs_nonneg _
  have f : 2*(s.card:ℝ)*μ ≤ 1+μ := by nlinarith
  rw [one_mul]
  apply le_of_mul_le_mul_left _ (show 0 < 1+μ by linarith)
  have e := mul_le_mul_of_nonneg_right f y
  linarith [congrArg (fun v : ℝ => (1+μ)*v) (RangeCert.split x s)]

def tetraL : (Fin 4 → ℝ) →ₗ[ℝ] V 3 where
  toFun x := triple ((x 0+x 1-x 2-x 3)/√3)
    ((x 0-x 1+x 2-x 3)/√3) ((x 0-x 1-x 2+x 3)/√3)
  map_add' x y := by ext i;fin_cases i <;> simp [triple] <;> ring
  map_smul' r x := by ext i;fin_cases i <;> simp [triple] <;> ring
def B := tetraL.toContinuousLinearMap
theorem table (i j : Fin 4) : ⟪B (basis i),B (basis j)⟫ = if i=j then 1 else -(1/3) := by
  have t : (√3:ℝ) ≠ 0 := by positivity
  have l (x y z : ℝ) : ![x,y,z] (2:Fin 3) = z := rfl
  fin_cases i <;> fin_cases j <;>
    simp (config := { decide := true }) [PiLp.inner_apply,Fin.sum_univ_three,B,basis,Pi.single_apply,tetraL,triple,l] <;>
    field_simp <;> norm_num

theorem exampleEdge :
    unit B ∧ (∀ i j, i ≠ j → |⟪B (basis i),B (basis j)⟫| = 1/3) ∧
    2 ≤ ⌊((1:ℝ)+1/(1/3))/2⌋₊ ∧ optimal B 2 ∧ ¬rsp B 2 := by
  have u : unit B := fun i => by rw [table,if_pos rfl]
  have v (i j : Fin 4) (n : i ≠ j) : |⟪B (basis i),B (basis j)⟫| = 1/3 := by
    rw [table,if_neg n];norm_num
  refine ⟨u,v,by norm_num,endpoint B (1/3) u (fun i j n => (v i j n).le)
    (by norm_num) 2 (by norm_num),?_⟩
  intro r
  have z : B (fun _ => 1) = 0 := by
    ext i;fin_cases i <;> norm_num [B,tetraL,triple]
  have a := (SmallP.sparkRule B 2).mpr (positiveRange B 2 r)
    (fun _ => 1) z (by intro e;have t := congrFun e 0;norm_num at t)
  norm_num [Sparse.supp] at a
end
end CohEdge
