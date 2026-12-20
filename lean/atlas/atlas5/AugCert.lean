import DualRepair
open Fused Finset Sparse LocalCert Noisy FibreTest Orders RangeCert
namespace DualRepair
noncomputable section
variable {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (A : (I → ℝ) →L[ℝ] F) (x : I → ℝ)
omit [DecidableEq I] in
theorem energySum (h : I → ℝ) :
    E (x+h) univ = E x univ + 2 * ∑ i, x i*h i + E h univ := by
  unfold E
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by simp only [Pi.add_apply];ring

omit [DecidableEq I] in
theorem energyPositive (n : x ≠ 0) : 0 < E x univ := by
  obtain ⟨i,p⟩ := Function.ne_iff.mp n
  exact (sq_pos_of_ne_zero (show x i ≠ 0 from p)).trans_le
    (single_le_sum (f:=fun i => x i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i))

theorem signed (c : onSupport A x) (b : cross A x) (h : I → ℝ) (z : A h = 0) :
    |∑ i, x i*h i| ≤ 2 * norm2 univ x * outside x h := by
  obtain ⟨w,p,r⟩ := correct A x c b x
  have e := annihilate A h z w
  have sub : norm2 (supp x) x ≤ norm2 univ x :=
    Real.sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros;exact sq_nonneg _))
  unfold outside
  conv_lhs => rw [← sub_zero (∑ i, _),← e,← sum_sub_distrib]
  rw [mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  by_cases t : i ∈ supp x
  · simp [p i t,(Sparse.mem x i).mp t,mul_comm]
  · have u : |w (a A i)| ≤ 2 * norm2 univ x := (r i t).trans (by linarith)
    have y : x i = 0 := by simpa [Sparse.mem] using t
    simpa [y,abs_mul,mul_comm] using mul_le_mul_of_nonneg_left u (abs_nonneg (h i))

def obj (α : ℝ) (y : I → ℝ) := OnePoint.mass y + E y univ / (2*α)
def wins (α : ℝ) := ∀ y, A y = A x → y ≠ x → obj α x < obj α y

theorem augmented (c : onSupport A x) (b : cross A x) {e q : ℝ} (n : near A x e q)
    (α : ℝ) (p : 0 < α) (slack : 2 * norm2 univ x ≤ α * (1 - (q+2*e))) :
    wins A x α := by
  intro y f ne
  let h := y-x
  have z : A h = 0 := by simp [h,f]
  have yx : x+h = y := by simp [h]
  have r := reduce A x _ (exactBound A x c b n) h z
  have lo := (abs_le.mp r).1
  have ls := (abs_le.mp (signed A x c b h z)).1
  have t := lower x h
  have v := mul_le_mul_of_nonneg_right slack (LocalCert.nonneg x h)
  have u := energyPositive h (sub_ne_zero.mpr ne)
  rw [← yx,obj,obj,energySum]
  rw [← sub_lt_sub_iff_right (OnePoint.mass (x+h)),add_sub_cancel_left]
  rw [add_sub_right_comm,lt_div_iff₀ (by positivity)]
  have d : E x univ / (2 * α) * (2*α) = E x univ := div_mul_cancel₀ _ (by positivity)
  linarith only [d,v,u,ls,mul_le_mul_of_nonneg_left lo p.le,mul_le_mul_of_nonneg_left t p.le]

theorem paperAug (c : onSupport A x) (b : cross A x) (n : near A x (1/4) (1/4))
    (α : ℝ) (p : 0 < α) (h : 8*norm2 univ x ≤ α) : wins A x α :=
  augmented A x c b n α p (by linarith)
end
end DualRepair
