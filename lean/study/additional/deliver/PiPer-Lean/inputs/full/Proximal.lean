import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Proximal
-- Scalar version. The hypothesis is the subgradient characterization,
-- with finite-valued costs, as in W2082473969 (2.15).
def certificate (f P : ℝ → ℝ) := ∀ x z, f (P x) + (x - P x)*(z - P x) ≤ f z
def firm (P : ℝ → ℝ) := ∀ x y, (P x - P y)^2 ≤ (x-y)*(P x - P y)
def intervals (P : ℝ → ℝ) := ∀ x y, x ≤ y → 0 ≤ P y - P x ∧ P y - P x ≤ y-x
def reflected (P : ℝ → ℝ) := ∀ x y, |(2*P x-x)-(2*P y-y)| ≤ |x-y|
def ordered (P : ℝ → ℝ) := Monotone P ∧ Monotone (fun x => x-P x)
def shrink (P : ℝ → ℝ) := ∀ x, min 0 x ≤ P x ∧ P x ≤ max 0 x

theorem of_cert (f P : ℝ → ℝ) (c : certificate f P) : firm P := by
  intro x y
  nlinarith [c x (P y), c y (P x)]

theorem ordered_iff (P : ℝ → ℝ) : ordered P ↔ intervals P := by
  constructor
  · rintro ⟨a,b⟩ x y h
    have q : x - P x ≤ y - P y := b h
    exact ⟨sub_nonneg.mpr (a h), by linarith⟩
  · intro H
    exact ⟨fun x y h => sub_nonneg.mp (H x y h).1, fun x y h => by
      change x - P x ≤ y - P y; linarith [(H x y h).2]⟩

theorem firm_iff (P : ℝ → ℝ) : firm P ↔ intervals P := by
  constructor
  · intro H x y h
    have hh := H y x
    constructor
    · by_contra! bad
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) bad.le]
    · by_contra! bad
      have pos : 0 < P y-P x := by linarith
      nlinarith [mul_lt_mul_of_pos_right bad pos]
  · intro H x y
    rcases le_total x y with h|h
    · nlinarith [mul_le_mul_of_nonneg_right (H x y h).2 (H x y h).1]
    · nlinarith [mul_le_mul_of_nonneg_right (H y x h).2 (H y x h).1]

theorem reflect_iff (P : ℝ → ℝ) : reflected P ↔ firm P := by
  unfold reflected firm
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  rw [← sq_le_sq]
  constructor <;> intro h <;> nlinarith

theorem fixes (f P : ℝ → ℝ) (c : certificate f P) (a : ℝ) :
    (∀ z, f a ≤ f z) ↔ P a = a := by
  constructor
  · intro H
    nlinarith [c a a,H (P a),sq_nonneg (a-P a)]
  · intro H z
    simpa [H] using c a z

theorem shrinks (P : ℝ → ℝ) (h : firm P) : shrink P ↔ P 0 = 0 := by
  constructor
  · intro H
    exact le_antisymm (by simpa using (H 0).2) (by simpa using (H 0).1)
  · intro e x
    have v := (firm_iff P).mp h
    rcases le_total 0 x with a|a
    · rw [min_eq_left a,max_eq_right a]
      simpa [e] using v 0 x a
    · rw [min_eq_right a,max_eq_left a]
      have q := v x 0 a
      constructor <;> linarith [q.1,q.2]

theorem scalar (f P : ℝ → ℝ) (c : certificate f P) :
    (∀ z, f 0 ≤ f z) ↔ shrink P :=
  (fixes f P c 0).trans (shrinks P (of_cert f P c)).symm

-- Finite orthonormal coordinates. No infinite series or extended reals.
variable {I : Type} [Fintype I] [DecidableEq I]
def energy (g : I → ℝ → ℝ) (v : I → ℝ) := ∑ i, g i (v i)
theorem separate (g : I → ℝ → ℝ) (u : I → ℝ) :
    (∀ v, energy g u ≤ energy g v) ↔ ∀ i z, g i (u i) ≤ g i z := by
  constructor
  · intro H i z
    let v : I → ℝ := fun j => if j = i then z else u j
    have eq : energy g v - energy g u = g i z - g i (u i) := by
      unfold energy
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · simp [v]
      · intro j _ ne; simp [v,ne]
      · simp
    linarith [H v]
  · intro H v
    exact Finset.sum_le_sum fun i _ => H i (v i)

theorem basis (f : I → ℝ → ℝ) (x p : I → ℝ) :
    (∀ v : I → ℝ, (∑ i, (f i (p i) + (x i-p i)^2/2)) ≤
      ∑ i, (f i (v i) + (x i-v i)^2/2)) ↔
    ∀ i z, f i (p i) + (x i-p i)^2/2 ≤ f i z + (x i-z)^2/2 :=
  separate (fun i u => f i u + (x i-u)^2/2) p
end Proximal
