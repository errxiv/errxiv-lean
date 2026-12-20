import HardProjection
open Finset
namespace Pivot
noncomputable section
variable {I E : Type} [LinearOrder I] [NormedAddCommGroup E] [NormedSpace ℝ E]

def sumV (s : Finset I) (v : I → E) (a : I → ℝ) := ∑ i ∈ s, a i • v i
def earlier (s : Finset I) (i : I) := s.filter (· < i)
def residual (s : Finset I) (v : I → E) (D : ℝ) :=
  ∀ i ∈ s, ∀ a : I → ℝ, 1 ≤ D * ‖v i + sumV (earlier s i) v a‖^2
def price (K D : ℝ) : ℕ → ℝ
  | 0 => 1
  | t+1 => D + price K D t * (2+2*K*D)
theorem positive {K D : ℝ} (hk : 0 ≤ K) (hd : 0 < D) (t : ℕ) :
    0 < price K D t := by
  induction t with
  | zero => simp [price]
  | succ t ih => rw [price];positivity

omit [LinearOrder I] in
theorem shift (s : Finset I) (v : I → E) (u : E) (a : I → ℝ) (b D : ℝ) (hd : 0 < D)
    (h : ∀ r, 1 ≤ D * ‖u + sumV s v r‖^2) :
    b^2 ≤ D * ‖b • u + sumV s v a‖^2 := by
  by_cases e : b = 0
  · rw [e,zero_pow (by decide : 2 ≠ 0)]; positivity
  let r := fun i => b⁻¹ * a i
  have eq : b • (u + sumV s v r) = b • u + sumV s v a := by
    rw [smul_add,sumV,sumV,smul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by rw [smul_smul,show b*r i = a i by unfold r; field_simp]
  rw [← eq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  linarith [mul_le_mul_of_nonneg_left (h r) (sq_nonneg b)]

theorem peel (s : Finset I) (v : I → E) (a : I → ℝ) {K D : ℝ}
    (hk : 0 ≤ K) (hd : 0 < D) (bound : ∀ j ∈ s, ‖v j‖^2 ≤ K)
    (h : residual s v D) : (∑ j ∈ s, (a j)^2) ≤ price K D s.card * ‖sumV s v a‖^2 := by
  induction s using Finset.induction_on_max with
  | h0 => simp [sumV]
  | step i t before ih =>
    have ne : i ∉ t := fun hi => lt_irrefl i (before i hi)
    have eq : earlier (insert i t) i = t := by
      simp [earlier,filter_insert,filter_eq_self.mpr before]
    have sub : residual t v D := by
      intro j hj r
      have z := h j (mem_insert_of_mem hj) r
      simpa [earlier,filter_insert,not_lt.mpr (before j hj).le] using z
    have old := ih (fun j hj => bound j (mem_insert_of_mem hj)) sub
    have hh := h i (mem_insert_self i t)
    rw [eq] at hh
    have last := shift t v (v i) a (a i) D hd hh
    have k := bound i (mem_insert_self i t)
    let w := (a i) • v i
    let z := sumV t v a
    have u : ‖w‖^2 ≤ K * D * ‖w+z‖^2 := by
      have e : ‖w‖^2 = (a i)^2 * ‖v i‖^2 := by
        rw [show w = a i • v i from rfl,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
      rw [e]
      change (a i)^2 ≤ D * ‖w+z‖^2 at last
      linarith [mul_le_mul_of_nonneg_left k (sq_nonneg (a i)),mul_le_mul_of_nonneg_left last hk]
    have tri : ‖z‖ ≤ ‖w+z‖ + ‖w‖ := by simpa using norm_sub_le (w+z) w
    have prev : ‖z‖^2 ≤ (2+2*K*D) * ‖w+z‖^2 := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) tri 2,sq_nonneg (‖w+z‖-‖w‖)]
    rw [sum_insert ne,card_insert_of_not_mem ne,price]
    have vstep : sumV (insert i t) v a = w+z := sum_insert ne
    rw [vstep]
    change (a i)^2 ≤ D * ‖w+z‖^2 at last
    change _ ≤ price K D t.card * ‖z‖^2 at old
    linarith [mul_le_mul_of_nonneg_left prev (positive hk hd t.card).le]
end
end Pivot
