import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- G is the real Gram matrix minus identity on normalized columns.
namespace Isometry
variable {I : Type} [DecidableEq I] (G : I → I → ℝ)

def error (s : Finset I) (x : I → ℝ) := ∑ i ∈ s, ∑ j ∈ s, G i j * x i * x j
def bound (k : ℕ) (δ : ℝ) := ∀ s : Finset I, s.card ≤ k → ∀ x : I → ℝ,
  |error G s x| ≤ δ * ∑ i ∈ s, (x i)^2
def coherent (μ : ℝ) := ∀ i j, i ≠ j → |G i j| ≤ μ

omit [DecidableEq I] in
theorem nested (k l : ℕ) (h : k ≤ l) (δ : ℝ) : bound G l δ → bound G k δ :=
  fun H s small => H s (small.trans h)
omit [DecidableEq I] in
theorem monotone_constant (k l : ℕ) (h : k ≤ l) (a b : ℝ)
    (ha : IsLeast {d | bound G k d} a) (hb : IsLeast {d | bound G l d} b) : a ≤ b :=
  ha.2 (nested G k l h b hb.1)

theorem coherence_bound (diag : ∀ i, G i i = 0) (μ : ℝ) (pos : 0 ≤ μ)
    (c : coherent G μ) (k : ℕ) : bound G k (((k:ℝ)-1)*μ) := by
  intro s small x
  let f := fun i j => |G i j*x i*x j|
  let a := fun i j => if i = j then (0:ℝ) else μ*(x i)^2
  have row : ∀ i ∈ s, (∑ j ∈ s, a i j) ≤ (((k:ℝ)-1)*μ)*(x i)^2 := by
    intro i hi
    have e : (∑ j ∈ s, a i j) + μ*(x i)^2 = (s.card:ℝ)*(μ*(x i)^2) := by
      have d : (∑ j ∈ s, if i = j then μ*(x i)^2 else (0:ℝ)) = μ*(x i)^2 := by simp [hi]
      calc
        _ = (∑ j ∈ s, a i j) + ∑ j ∈ s, if i = j then μ*(x i)^2 else (0:ℝ) := congrArg _ d.symm
        _ = ∑ _j ∈ s, μ*(x i)^2 := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : i = j <;> simp [a,hj]
        _ = _ := by simp
    have le : (s.card:ℝ) ≤ (k:ℝ) := by exact_mod_cast small
    linarith [mul_le_mul_of_nonneg_right le (mul_nonneg pos (sq_nonneg (x i)))]
  have point : ∀ i j, 2*f i j ≤ a i j + a j i := by
    intro i j
    by_cases eq : i = j
    · subst j; simp [a,f,diag]
    simp only [f,a,if_neg eq,if_neg (Ne.symm eq),abs_mul]
    have aux : 2*(|x i| * |x j|) ≤ (x i)^2+(x j)^2 := by
      nlinarith [sq_nonneg (|x i|-|x j|),sq_abs (x i),sq_abs (x j)]
    nlinarith [mul_le_mul_of_nonneg_left aux pos,
      mul_le_mul_of_nonneg_right (c i j eq) (mul_nonneg (abs_nonneg (x i)) (abs_nonneg (x j)))]
  have e : |error G s x| ≤ ∑ i ∈ s, ∑ j ∈ s, f i j :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
  have twice : 2*(∑ i ∈ s, ∑ j ∈ s, f i j) ≤
      (∑ i ∈ s, ∑ j ∈ s, a i j) + ∑ i ∈ s, ∑ j ∈ s, a j i := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => point i j
  rw [Finset.sum_comm (f := fun i j => a j i)] at twice
  rw [Finset.mul_sum]
  linarith [Finset.sum_le_sum row]

theorem order_two (diag : ∀ i, G i i = 0) (symm : ∀ i j, G i j = G j i)
    (μ : ℝ) (pos : 0 ≤ μ) : coherent G μ ↔ bound G 2 μ := by
  constructor
  · have e : (((2:ℕ):ℝ)-1)*μ = μ := by norm_num
    intro c
    rw [← e]
    exact coherence_bound G diag μ pos c 2
  · intro H i j ne
    have t := H {i,j} (by simp [ne]) (fun _ => 1)
    simp [error,ne,diag,symm j i] at t
    have z := abs_le.mp t
    exact abs_le.mpr ⟨by linarith [z.1],by linarith [z.2]⟩
end Isometry
