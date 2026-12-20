import ShiftedTail
open scoped RealInnerProductSpace
open Real Finset
namespace Shifted
noncomputable section
-- Coordinates in the Hilbert-Schmidt orthonormal Hermitian basis
-- E11, E22, (E12+E21)/sqrt 2, i(E12-E21)/sqrt 2.
abbrev H := EuclideanSpace ℝ (Fin 4)
def w (i : Fin 4) : H := EuclideanSpace.single i 1
def P : H →ₗ[ℝ] H := LinearMap.id - (LinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 4 => ℝ) 1
  |>.comp (EuclideanSpace.equiv (Fin 4) ℝ).toLinearMap |>.smulRight (w 1))
theorem onb (i j : Fin 4) : ⟪w i,w j⟫ = if i=j then 1 else 0 := by
  by_cases e : i=j
  · subst j;simp [w,EuclideanSpace.inner_single_left]
  · simp [w,EuclideanSpace.inner_single_left,e,Ne.symm e]
theorem projW : P (w 0) = w 0 := by
  simp [P,w,EuclideanSpace.single_apply]

def uniformFour (e : Fin 4 → Prop) [DecidablePred e] :=
  (∑ i, if e i then (1:ℝ) else 0)/4

open Classical in
theorem concrete : ‖w 0‖ = 1 ∧
    exp (-((1/2-√(2*2/(1/2)))^2)*(1/2)/(8*2)) <
      uniformFour (fun i => (1/2)*‖w 0‖ ≤ ‖P (sample w i (w 0))-w 0‖) := by
  obtain ⟨a,t⟩ := basisCounter w onb P projW
  have h : ‖w 0‖ = 1 := by
    have v := onb 0 0
    rw [real_inner_self_eq_norm_sq,if_pos rfl] at v
    nlinarith [norm_nonneg (w 0)]
  exact ⟨h,by simpa only [uniformFour,if_pos (a _),sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat,mul_one,div_self (show (4:ℝ) ≠ 0 by norm_num)] using t⟩
end
end Shifted
