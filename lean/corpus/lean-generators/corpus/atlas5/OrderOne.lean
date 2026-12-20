import Orders
open Finset Real Orders
namespace OrderOne
noncomputable section
-- The two columns are identical; the observation has one real component.
theorem singleton : RIP (fun _ : Fin 2 => (1:ℝ)) 1 0 := by
  intro s hs x
  rcases Nat.eq_zero_or_pos s.card with e|e
  · have h := Finset.card_eq_zero.mp e
    simp [h,gap,W,E]
  obtain ⟨i,h⟩ := Finset.card_eq_one.mp (show s.card=1 by omega)
  simp [h,gap,W,E,sq_abs]

def feasible (a b : ℝ) := |1-(a+b)| ≤ 1/10
def minimizer (a b : ℝ) := feasible a b ∧
    ∀ x y : ℝ, feasible x y → |a|+|b| ≤ |x|+|y|
theorem optimum : minimizer 0 (9/10) := by
  refine ⟨by norm_num [feasible,abs_le],fun x y h => ?_⟩
  have hi := (abs_le.mp h).2
  norm_num [abs_div]
  linarith [le_abs_self x,le_abs_self y]
theorem dantzig (x y : ℝ) :
    (max |1*(1-(x+y))| |1*(1-(x+y))| ≤ 1/10) ↔ feasible x y := by simp [feasible]
def dist (a b : ℝ) := √((a-1)^2 + b^2)
theorem violation : (1/10:ℝ) / (307/1000 - 0) < dist 0 (9/10) := by
  unfold dist
  apply (lt_sqrt (by norm_num)).mpr
  norm_num
theorem noSelector (a b : ℝ) :
    ¬ (dist a b ≤ (1/10) / (307/1000) ∧ dist b a ≤ (1/10) / (307/1000)) := by
  rintro ⟨h,k⟩
  unfold dist at h k
  have h' := (sqrt_le_iff.mp h).2
  have k' := (sqrt_le_iff.mp k).2
  nlinarith [sq_nonneg (a-1/2),sq_nonneg (b-1/2)]
end
end OrderOne
