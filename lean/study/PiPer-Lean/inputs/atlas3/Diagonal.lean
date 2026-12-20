import FuseRule
namespace Fused
noncomputable section
variable {I : Type} [Fintype I]
def diagonal (a x : I → ℝ) := ∑ i, a i * |x i|
def shrink (a y : I → ℝ) (i : I) := soft (a i) (y i)
theorem strong (a : I → ℝ) (h : ∀ i, 0 ≤ a i) (y z : I → ℝ) :
    value (diagonal a) y (shrink a y) + (∑ i,(z i-shrink a y i)^2/2) ≤
      value (diagonal a) y z := by
  unfold value diagonal shrink
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have t := threshold (h i) (y i) (z i)
  dsimp only at t
  linarith

theorem unique (a : I → ℝ) (h : ∀ i, 0 ≤ a i) (y z : I → ℝ) :
    optimal (diagonal a) y z ↔ z = shrink a y := by
  constructor
  · intro b
    ext i
    have p := strong a h y z
    have t := b (shrink a y)
    have m : (z i-shrink a y i)^2/2 ≤ ∑ j,(z j-shrink a y j)^2/2 :=
      Finset.single_le_sum (f:=fun j => (z j-shrink a y j)^2/2)
        (fun _ _ => by positivity) (Finset.mem_univ _)
    nlinarith only [p,t,m]
  · intro e q
    rw [e]
    exact (le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => by positivity))).trans
      (strong a h y q)
end
end Fused
