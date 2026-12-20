import NeighborMass
open Finset
namespace NeighborMass
noncomputable section
variable {I J : Type} [DecidableEq I] [Fintype J] [DecidableEq J]
    (f : I → Finset J) (k : ℕ) (d : ℕ) (ε : ℝ)
def row (S : Finset I) (x : I → ℝ) (j : J) := ∑ i ∈ S, if j ∈ f i then x i else 0
def mag (x : I → ℝ) (i : I) := |x i|
omit [DecidableEq I] in
theorem total (reg : ∀ i, (f i).card = d) (S : Finset I) (x : I → ℝ) :
    ∑ j,row f S x j = d*(∑ i ∈ S,x i) := by
  unfold row
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun i _ => by simp [← sum_filter,reg]
omit [DecidableEq I] [Fintype J] in
theorem upper (S : Finset I) (x : I → ℝ) (j : J) :
    |row f S x j| ≤ row f S (mag x) j := by
  unfold row
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by
    unfold mag;split <;> simp)
omit [Fintype J] in
theorem charged (S : Finset I) (x : I → ℝ) (i : I) (hi : i ∈ S) (j : J) (hj : j ∈ f i) :
    2 * |x i| ≤ |row f S x j| + row f S (mag x) j := by
  have e (u : I → ℝ) : row f S u j = u i + row f (S.erase i) u j := by
    unfold row;rw [← add_sum_erase S (fun l => if j ∈ f l then u l else 0) hi,if_pos hj]
  have h := abs_sub (row f S x j) (row f (S.erase i) x j)
  rw [e x,add_sub_cancel_right] at h
  rw [e x,e (mag x)]
  have t := upper f (S.erase i) x j
  change _ ≤ _ + (|x i| + _)
  linarith

theorem rip (reg : ∀ i, (f i).card = d) (ex : expands f k ((1-ε)*d))
    (S : Finset I) (small : S.card ≤ k) (x : I → ℝ) :
    (1-2*ε)*d*(∑ i ∈ S,|x i|) ≤ (∑ j, |row f S x j|) ∧
    (∑ j, |row f S x j|) ≤ d*(∑ i ∈ S,|x i|) := by
  have a := total f d reg S (mag x)
  have b := sum_le_sum (s := univ) (fun j _ => upper f S x j)
  have v := lift _ _ _ ex S small (mag x) (fun i _ => abs_nonneg _)
    (fun j => (|row f S x j| + row f S (mag x) j)/2) (fun j =>
      div_nonneg (add_nonneg (abs_nonneg _) ((abs_nonneg _).trans (upper f S x j))) (by norm_num))
    (fun i hi j hj => by
      change |x i| ≤ (|row f S x j| + row f S (mag x) j)/2
      linarith [charged f S x i hi j hj])
  rw [← sum_div,sum_add_distrib,a] at v
  refine ⟨?_,b.trans a.le⟩
  change (1-2*ε)*d*(∑ i ∈ S,mag x i) ≤ _
  linarith
end
end NeighborMass
