import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Uniform
variable {I F : Type} [Fintype I] [DecidableEq I] [AddCommGroup F]
variable (A : (I → ℝ) →+ F) (S : Finset I) (C : ℝ)
def M (T : Finset I) (x : I → ℝ) := ∑ i ∈ T, |x i|
def NSP := ∀ h, A h = 0 → C * M S h ≤ M Sᶜ h
def stable := ∀ x y, A y = A x → M Finset.univ y ≤ M Finset.univ x →
  M Finset.univ (y-x) ≤ 2*(C+1)/(C-1)*M Sᶜ x

omit [Fintype I] [DecidableEq I] in
theorem nonneg (x : I → ℝ) : 0 ≤ M S x := Finset.sum_nonneg fun _ _ => abs_nonneg _
theorem split (x : I → ℝ) : M S x + M Sᶜ x = M Finset.univ x :=
  Finset.sum_add_sum_compl S (fun i => |x i|)

theorem forward (hc : 1 < C) (H : NSP A S C) : stable A S C := by
  intro x y ha cost
  let h := y-x
  have gap := H h (by simp [h,ha])
  have a : M S x ≤ M S y + M S h := by
    unfold M
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by simpa [h] using abs_sub (y i) (y i - x i)
  have b : M Sᶜ h ≤ M Sᶜ y + M Sᶜ x := by
    unfold M
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => abs_sub (y i) (x i)
  have bd : M Sᶜ h - M S h ≤ 2*M Sᶜ x := by linarith [split S x,split S y]
  change M Finset.univ h ≤ _
  rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < C-1),← split S h]
  nlinarith only [gap,mul_le_mul_of_nonneg_left bd (show 0 ≤ C+1 by linarith)]

-- Choose a feasible competitor with equal cost, or zero target tail.
theorem witness (h : I → ℝ) :
    ∃ x, M Finset.univ (x+h) ≤ M Finset.univ x ∧
      (2 * M Sᶜ x = M Sᶜ h - M S h ∨ M Sᶜ x = 0) := by
  have r : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (1-t)*M Sᶜ h ≤ M S h + t*M Sᶜ h ∧
      (2*(t*M Sᶜ h) = M Sᶜ h - M S h ∨ t*M Sᶜ h = 0) := by
    rcases le_or_gt (M Sᶜ h) (M S h) with e|e
    · exact ⟨0,le_rfl,zero_le_one,by simpa using e,Or.inr (zero_mul _)⟩
    have pos : 0 < 2*M Sᶜ h := by linarith [nonneg S h]
    let t := (M Sᶜ h - M S h)/(2*M Sᶜ h)
    have eq : t*(2*M Sᶜ h) = M Sᶜ h - M S h := div_mul_cancel₀ _ pos.ne'
    refine ⟨t,div_nonneg (by linarith) pos.le,?_,by linarith,Or.inl (by linarith)⟩
    exact (div_le_iff₀ pos).mpr (by linarith [nonneg S h])
  obtain ⟨t,lo,hi,bd,choice⟩ := r
  let x := fun i => if i ∈ S then -h i else -(t*h i)
  have a : M S x = M S h := Finset.sum_congr rfl fun i hS => by simp [x,hS]
  have b : M Sᶜ x = t*M Sᶜ h := by
    unfold M
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hS => by
      simp [x,Finset.mem_compl.mp hS,abs_mul,abs_of_nonneg lo]
  have c : M S (x+h) = 0 := Finset.sum_eq_zero fun i hS => by simp [x,hS]
  have d : M Sᶜ (x+h) = (1-t)*M Sᶜ h := by
    unfold M
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hS
    have id : (x+h) i = (1-t)*h i := by
      simp only [Pi.add_apply,x,if_neg (Finset.mem_compl.mp hS)]
      ring
    rw [id,abs_mul,abs_of_nonneg (sub_nonneg.mpr hi)]
  refine ⟨x,?_,?_⟩
  · rwa [← split S,← split S x,c,d,a,b,zero_add]
  · rwa [b]

theorem reverse (hc : 1 < C) (H : stable A S C) : NSP A S C := by
  intro h ha
  obtain ⟨x,bd,e⟩ := witness S h
  have u := H x (x+h) (by rw [map_add,ha,add_zero]) bd
  rw [add_comm x h,add_sub_cancel_right,← split S h,div_mul_eq_mul_div,
      le_div_iff₀ (by linarith : 0 < C-1)] at u
  rcases e with e|e
  · nlinarith only [u,e,congrArg (fun z : ℝ => C*z) e]
  · rw [e,mul_zero] at u
    have z := nonpos_of_mul_nonpos_left u (by linarith : 0 < C-1)
    have h0 : M S h = 0 := by linarith [nonneg S h,nonneg Sᶜ h]
    rw [h0,mul_zero];exact nonneg _ _
theorem repaired (hc : 1 < C) : NSP A S C ↔ stable A S C :=
  ⟨forward A S C hc,reverse A S C hc⟩
end Uniform
