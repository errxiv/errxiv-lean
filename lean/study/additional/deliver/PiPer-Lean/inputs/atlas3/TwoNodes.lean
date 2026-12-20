import Threshold
import FuseRule
namespace Fused
noncomputable section
def edge : Graph Bool Unit := ⟨fun _ => false,fun _ => true,fun _ => 2,fun _ => by norm_num⟩
def observed (u : ℝ) (i : Bool) := if i then (0:ℝ) else u
theorem two (u : ℝ) (lo : 0 ≤ u) (hi : u ≤ 4) :
    optimal (tv edge) (observed u) (fun _ => u/2) := by
  intro z
  simp [value,Fintype.sum_bool,observed,tv,edge]
  have c := (mul_le_mul_of_nonneg_left (le_abs_self (z false-z true)) lo).trans
    (mul_le_mul_of_nonneg_right hi (abs_nonneg _))
  nlinarith [sq_nonneg (z true-u/2),sq_nonneg (z false-u/2)]
theorem wrongOrder :
    optimal (tv edge) (observed 2) (fun _ => 1) ∧
    optimal (addPenalty (tv edge) abs) (observed 2) (fun _ => 0) ∧
    optimal (tv edge) (soft 1 ∘ observed 2) (fun _ => 1/2) ∧
    ¬ optimal (addPenalty (tv edge) abs) (observed 2) (fun _ => 1/2) := by
  have e := two 2 (by norm_num) (by norm_num)
  norm_num at e
  refine ⟨e,?_,?_,?_⟩
  · have w := lemmaA1 edge (show (0:ℝ) ≤ 1 from zero_le_one) _ _ e
    simpa [sign] using w
  · have eq : soft 1 ∘ observed 2 = observed 1 := by
      ext i;cases i <;> norm_num [soft,observed]
    rw [eq]
    exact two 1 zero_le_one (by norm_num)
  · intro h
    have n := h (fun _ => 0)
    norm_num [value,addPenalty,Fintype.sum_bool,tv,edge,observed,abs_div] at n
end
end Fused
