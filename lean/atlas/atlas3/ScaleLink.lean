import Scaling
open Sparse SmallP Orders Noisy
namespace Scaling
noncomputable section
variable {I H : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup H] [NormedSpace ℝ H]
variable (A : (I → ℝ) →L[ℝ] H) (k : ℕ)
omit [DecidableEq I] in
theorem choose : bounds A k → scalable A k := by
  rintro ⟨l,u,hl,hu,h⟩
  have p := add_pos hl hu
  refine ⟨(l+u)⁻¹,by positivity,u/(l+u),by positivity,(div_lt_one p).mpr (by linarith),?_⟩
  intro x hx
  obtain ⟨a,b⟩ := h x hx
  rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p)]
  have z : 1-u/(l+u) = (l+u)⁻¹*l := by field_simp
  rw [z,mul_assoc]
  refine ⟨mul_le_mul_of_nonneg_left a (by positivity),?_⟩
  apply (mul_le_mul_of_nonneg_left b (inv_pos.mpr p).le).trans
  rw [←mul_assoc,inv_mul_eq_div]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Noisy.nonneg _ _)

omit [DecidableEq I] in
theorem necessary : scalable A k → spark A k := by
  rintro ⟨t,_,d,_,hi,h⟩ x hx ne
  change A x = 0 at hx
  by_contra! b
  have z := (h x b).1
  rw [ContinuousLinearMap.smul_apply,hx,smul_zero,norm_zero] at z
  exact not_le.mpr (mul_pos (sub_pos.mpr hi) (positive x ne)) z

theorem criterion : injective A k ↔ scalable A k :=
  ⟨fun h => choose A k (fromKernel A k ((sparkRule A k).mpr h)),
    fun h => (sparkRule A k).mp (necessary A k h)⟩

omit [DecidableEq I] in
theorem sufficient : fixedScale A k → scalable A k := by
  intro h
  exact ⟨1,zero_lt_one,by rwa [one_smul]⟩

abbrev X := Fin 3 → ℝ
abbrev Y := EuclideanSpace ℝ (Fin 2)
def exampleLinear : X →ₗ[ℝ] Y where
  toFun x := (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 => 3*(x (Fin.castSucc i) - x 2))
  map_add' x y := by ext i;change 3*((x (Fin.castSucc i)+y (Fin.castSucc i))-(x 2+y 2))=3*(x (Fin.castSucc i)-x 2)+3*(y (Fin.castSucc i)-y 2);ring
  map_smul' t x := by ext i;change 3*(t*x (Fin.castSucc i)-t*x 2)=t*(3*(x (Fin.castSucc i)-x 2));ring
def exampleMap := exampleLinear.toContinuousLinearMap

theorem exampleKernel : spark exampleMap 1 := by
  intro x hx ne
  change exampleLinear x = 0 at hx
  have d (i : Fin 2) : 3*(x i.castSucc-x 2) = 0 := by
    change exampleLinear x i = _
    rw [hx];rfl
  have a : x 0 = x 2 := by have e : 3*(x 0-x 2) = 0 := d 0;linarith
  have b : x 1 = x 2 := by have e : 3*(x 1-x 2) = 0 := d 1;linarith
  have f (i : Fin 3) : x i = x 2 := by fin_cases i;exact a;exact b;rfl
  have z : x 2 ≠ 0 := fun e => ne (funext fun i => (f i).trans e)
  have q : supp x = Finset.univ := Finset.eq_univ_of_forall
    (fun i => (Sparse.mem x i).mpr (by rw [f];exact z))
  rw [q];simp

theorem unscaledFails : ¬fixedScale exampleMap 1 := by
  rintro ⟨δ,_,hd,h⟩
  let x := fun i : Fin 3 => if i=0 then (1:ℝ) else 0
  have sm : supp x = {0} := by ext;simp [Sparse.mem,x]
  have sz : size x = 1 := by simp [size,norm2,E,x]
  have norm : 3 ≤ ‖exampleMap x‖ := by
    have p := PiLp.norm_apply_le (exampleMap x) 0
    have e : exampleMap x 0 = 3 := by change (3:ℝ)*(1-0)=3;ring
    rw [e,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<3)] at p
    exact p
  have v := (h x (by rw [sm];decide)).2
  rw [sz] at v
  linarith
theorem lostScale : injective exampleMap 1 ∧ ¬fixedScale exampleMap 1 ∧ scalable exampleMap 1 :=
  ⟨(sparkRule _ _).mp exampleKernel,unscaledFails,choose _ _ (fromKernel _ _ exampleKernel)⟩
end
end Scaling
