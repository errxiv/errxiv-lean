import GramCases
import Compression
open scoped RealInnerProductSpace
open Orders
namespace Simplex
noncomputable section
abbrev I := Fin 16
abbrev H := Space I
def v (i : I) : H := EuclideanSpace.single (some i) 1
def w : H := ∑ i,v i
def a (i : I) := (√(16/15) : ℝ) • (v i - (1/16:ℝ) • w)
theorem delta (i j : I) : ⟪v i,v j⟫ = if i=j then 1 else 0 := by
  by_cases e : i=j
  · subst j;simp [v,EuclideanSpace.inner_single_left]
  · simp [v,EuclideanSpace.inner_single_left,e,Ne.symm e]
theorem cross (i : I) : ⟪v i,w⟫ = 1 := by
  rw [w,inner_sum];simp only [delta];simp
theorem length : ⟪w,w⟫ = 16 := by
  conv => lhs; arg 1; unfold w
  rw [sum_inner];simp only [cross];simp
theorem gram : centered a = Tables.off (-1/15) := by
  ext i j
  simp only [centered,a,real_inner_smul_left,real_inner_smul_right,inner_sub_left,inner_sub_right,
    delta,cross,length,real_inner_comm (v j) w,Tables.off]
  split <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 16/15)]

theorem normalized (i : I) : ‖a i‖^2 = 1 := by
  have b := congrFun (congrFun gram i) i
  simp only [centered,Tables.off,ite_true,real_inner_self_eq_norm_sq] at b
  linarith

theorem fourth : RIP a 4 (1/5) := by
  rw [centeredRule,gram]
  have diag : ∀ i : I, Tables.off (-1/15) i i = 0 := by simp [Tables.off]
  have c : Isometry.coherent (I:=I) (Tables.off (-1/15)) (1/15) := by
    intro i j ne
    norm_num [Tables.off,ne,abs_div]
  have h := Isometry.coherence_bound _ diag _ (by norm_num) c 4
  norm_num at h ⊢
  exact h

theorem vanishes : W a (fun _ => 1) Finset.univ = 0 := by
  simp only [W,a,one_smul,← Finset.smul_sum,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin]
  change (√(16/15) : ℝ) • (w - (1/16:ℝ) • ((16:ℕ) • w)) = _
  rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  norm_num

def BP (b : H) (ε : ℝ) (y : I → ℝ) :=
  ‖b-W a y Finset.univ‖ ≤ ε ∧
  ∀ z, ‖b-W a z Finset.univ‖ ≤ ε → Fibres.loss y ≤ Fibres.loss z

theorem zeroOptimal (ε : ℝ) (h : 0 ≤ ε) : ∀ y, BP 0 ε y ↔ y=0 := by
  have u : ‖(0:H)-W a 0 Finset.univ‖ ≤ ε := by simpa [W] using h
  intro y
  constructor
  · intro t
    have v := t.2 0 u
    exact Fibres.zeroLoss (by simpa [Fibres.loss,Uniform.M] using v)
  · intro t
    subst y
    refine ⟨u,fun z _ => ?_⟩
    simpa [Fibres.loss,Uniform.M] using Uniform.nonneg Finset.univ z

theorem contradiction (C : ℝ) :
    RIP a 3 (1/5) ∧ RIP a 4 (1/5) ∧ (1/5:ℝ)+3*(1/5)<2 ∧
    ∃ (x : I → ℝ) (ε : ℝ), 0 < ε ∧ W a x Finset.univ=0 ∧
      BP 0 ε 0 ∧ (C*ε)^2 < E (x-0) Finset.univ := by
  let b := |C|+1
  refine ⟨Orders.restrict _ fourth (by decide),fourth,by norm_num,fun _ => b,1,
    zero_lt_one,?_,(zeroOptimal _ zero_le_one 0).mpr rfl,?_⟩
  · have z := congrArg (fun t => b • t) vanishes
    simpa only [W,one_smul,Finset.smul_sum,smul_zero] using z
  · simp [E,b]
    nlinarith [sq_abs C,abs_nonneg C,sq_nonneg C]
end
end Simplex
