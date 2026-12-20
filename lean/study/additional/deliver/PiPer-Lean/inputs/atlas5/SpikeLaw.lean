import TightNoise
open Real Filter Topology
namespace SpikeLaw
noncomputable section
-- At level j, share p j equally between the two signs of a j.
def p (j : ℕ) : ℝ := (1/8)^(j+1)
def a (j : ℕ) : ℝ := 2^(j+1)
theorem mass : HasSum p (1/7) := by
  convert (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num)).mul_left (1/8) using 1
  · funext j;unfold p;rw [pow_succ']
  · norm_num
theorem signed : HasSum (fun j => (p j/2)*(a j) + (p j/2)*(-a j)) 0 := by
  simp only [mul_neg,add_neg_cancel]
  exact hasSum_zero
theorem first : HasSum (fun j => p j * a j) (1/3) := by
  convert (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_left (1/4) using 1
  · funext j;unfold p a
    rw [← mul_pow,show (1/8:ℝ)*2=1/4 by norm_num,pow_succ']
  · norm_num
theorem variance : HasSum (fun j => p j * (a j)^2) 1 := by
  convert (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left (1/2) using 1
  · funext j; unfold p a
    rw [← pow_mul,mul_comm (j+1) 2,pow_mul,← mul_pow,show (1/8:ℝ)*2^2=1/2 by norm_num,pow_succ']
  · norm_num
theorem fourth (j : ℕ) : p j * (a j)^4 = 2^(j+1) := by
  unfold p a
  rw [← pow_mul,mul_comm (j+1) 4,pow_mul,← mul_pow];norm_num
def n (r : ℕ) : ℕ := 4^r
def count (r : ℕ) := n r * (2 * n r)
theorem normalize (r : ℕ) : a (r+1) / √(n r) = 4 := by
  have e : √(n r) = (2:ℝ)^r := by
    unfold n
    push_cast
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,mul_comm 2 r,pow_mul,sqrt_sq (by positivity)]
  rw [e,div_eq_iff (by positivity)]
  unfold a
  ring
theorem many (r : ℕ) : (count r:ℝ) * p (r+1) = 2^r/32 := by
  unfold count n p
  push_cast
  rw [show (4:ℝ)=2^2 by norm_num,show (1/8:ℝ)=(2^3)⁻¹ by norm_num]
  rw [inv_pow,← pow_mul,← pow_mul,← div_eq_mul_inv]
  field_simp
  ring
theorem chance (r : ℕ) : (1 - p (r+1))^(count r) ≤ exp (-(2^r/32)) := by
  rw [← many,← mul_neg,exp_nat_mul]
  have le : p (r+1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact pow_le_pow_left₀ (sub_nonneg.mpr le)
    (by linarith [add_one_le_exp (-p (r+1))]) _
end
end SpikeLaw
