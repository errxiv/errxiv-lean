import Orders
import Mathlib.Data.Real.Sqrt
open Finset Real
namespace ShiftPanel
noncomputable section

theorem remainder (q r u v s : ℝ) :
    (r*u+s)^2 - (q+r)*((u+v)*s-q*u*v+r*v^2) =
    (r*(u-v)-(s-q*v))^2 + (3*r-q)*(u-v)*(s-q*v) + 2*r*(q+r)*(u-v)*v := by ring

theorem scalar {q r u v s : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) (bound : q ≤ 3*r)
    (hv : 0 ≤ v) (hu : v ≤ u) (hs : q*v ≤ s) :
    (q+r)*((u+v)*s-q*u*v+r*v^2) ≤ (r*u+s)^2 := by
  apply sub_nonneg.mp
  rw [remainder]
  have := sub_nonneg.mpr hu
  have := sub_nonneg.mpr hs
  have := sub_nonneg.mpr bound
  positivity

variable (q r : ℕ)
def three := ∀ (a : Fin r → ℝ) (b : Fin q → ℝ) (c : Fin r → ℝ) (u v : ℝ),
   0 ≤ v → v ≤ u → (∀ i, u ≤ a i) → (∀ i, v ≤ b i ∧ b i ≤ u) → (∀ i, 0 ≤ c i ∧ c i ≤ v) →
   (q+(r:ℝ)) * ((∑ i, b i ^ 2) + (∑ i, c i ^ 2)) ≤ ((∑ i, a i) + ∑ i, b i)^2
def flat := ∀ (b : Fin q → ℝ) (u v : ℝ),
   0 ≤ v → v ≤ u → (∀ i, v ≤ b i ∧ b i ≤ u) →
   (q+(r:ℝ)) * ((∑ i, b i ^ 2) + r*v^2) ≤ (r*u + ∑ i, b i)^2
def cut := ∀ t : ℕ, t ≤ q → (q+r)*t ≤ (r+t)^2

theorem mid : q ≤ 3*r → flat q r := by
  intro bound b u v hv hu g
  have hs : (q:ℝ)*v ≤ ∑ i, b i := by
    simpa using (sum_le_sum (s := (univ:Finset (Fin q))) (fun i _ => (g i).1))
  have cap : ∑ i, b i^2 ≤ (u+v)*(∑ i, b i) - q*u*v := by
    have k (i : Fin q) : b i ^ 2 ≤ (u+v)*b i - u*v := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (g i).1) (sub_nonneg.mpr (g i).2)]
    have l := sum_le_sum (s := univ) (fun i _ => k i)
    rw [sum_sub_distrib,← mul_sum] at l
    simpa [mul_assoc] using l
  refine le_trans ?_ (scalar (by positivity) (by positivity)
    (show (q:ℝ) ≤ 3*r by exact_mod_cast bound) hv hu hs)
  exact mul_le_mul_of_nonneg_left (add_le_add_right cap _) (by positivity)
theorem full : flat q r → three q r := by
  intro h a b c u v hv hu x y z
  have A : r*u ≤ ∑ i, a i := by simpa using sum_le_sum (s:=univ) (fun i _ => x i)
  have C : ∑ i, c i^2 ≤ r*v^2 := by
    have k (i : Fin r) : c i ^ 2 ≤ v^2 := by
      exact pow_le_pow_left₀ (z i).1 (z i).2 _
    simpa using sum_le_sum (s:=univ) (fun i _ => k i)
  have B : 0 ≤ ∑ i, b i := sum_nonneg (fun i _ => hv.trans (y i).1)
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add_left C _) (by positivity)) ?_
  refine (h b u v hv hu y).trans ?_
  exact pow_le_pow_left₀ (add_nonneg (mul_nonneg (by positivity) (hv.trans hu)) B) (add_le_add_right A _) _

theorem binary : three q r → cut q r := by
  intro h t ht
  obtain ⟨s,_,ct⟩ := exists_subset_card_eq (s := (univ:Finset (Fin q))) (by simpa using ht : t ≤ _)
  let b : Fin q → ℝ := fun i => if i ∈ s then 1 else 0
  have sb : ∑ i, b i = (t:ℝ) := by simp [b,← sum_filter,ct]
  have sq (i : Fin q) : b i ^ 2 = b i := by unfold b;split <;> norm_num
  have le := h (fun _ => 1) b (fun _ => 0) 1 0 le_rfl zero_le_one (fun _ => le_rfl)
    (fun i => by unfold b;split <;> norm_num) (fun _ => ⟨le_rfl,le_rfl⟩)
  simp only [sq,sb] at le
  have u : ((q:ℝ)+r)*t ≤ (r+(t:ℝ))^2 := by simpa using le
  exact_mod_cast u
theorem sharp (p : 0 < r) : cut q r → q ≤ 3*r := by
  intro h
  by_contra! bad
  have b := h r (by omega)
  nlinarith
theorem common (p : 0 < q) (h : q ≤ 3*r)
    (a : Fin r → ℝ) (b : Fin q → ℝ) (c : Fin r → ℝ) (u v : ℝ)
    (hv : 0 ≤ v) (hu : v ≤ u) (x : ∀ i, u ≤ a i)
    (y : ∀ i, v ≤ b i ∧ b i ≤ u) (z : ∀ i, 0 ≤ c i ∧ c i ≤ v) :
    √((∑ i, b i ^ 2) + (∑ i, c i ^ 2)) ≤ ((∑ i, a i) + ∑ i, b i)/√(q+(r:ℝ)) := by
  have A := sum_nonneg (s:=univ) (fun i _ => (hv.trans hu).trans (x i))
  have B := sum_nonneg (s:=univ) (fun i _ => hv.trans (y i).1)
  have ss : 0 ≤ (∑ i, b i ^ 2) + (∑ i, c i ^ 2) :=
    add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  rw [le_div_iff₀ (by positivity),← Real.sqrt_mul ss,Real.sqrt_le_iff,mul_comm]
  exact ⟨add_nonneg A B, full q r (mid q r h) a b c u v hv hu x y z⟩
end
end ShiftPanel
