import Isometry
import Mathlib.Algebra.Module.Pi

/- Fixed support quadratic form. Move the linear and constant terms
   freely. Isometry.error uses the centered Gram matrix G = Gram - I. -/
namespace Descent
open Isometry
variable {I : Type} (G : I → I → ℝ)
def e (s : Finset I) (x : I → ℝ) := ∑ i ∈ s, (x i)^2
def cross (s : Finset I) (x y : I → ℝ) := ∑ i ∈ s, ∑ j ∈ s, G i j * x i * y j
noncomputable def q (s : Finset I) (x : I → ℝ) := (e s x + error G s x)/2
noncomputable def tangent (s : Finset I) (x h : I → ℝ) :=
  (∑ i ∈ s, x i*h i) + (cross G s x h + cross G s h x)/2

theorem expansion (s : Finset I) (x h : I → ℝ) :
    q G s (x+h) - q G s x - tangent G s x h = (e s h + error G s h)/2 := by
  have lin : e s (x+h) = e s x + 2*(∑ i ∈ s, x i*h i) + e s h := by
    unfold e
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.add_apply]; ring
  have quad : error G s (x+h) = error G s x + cross G s x h + cross G s h x + error G s h := by
    unfold error cross
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [Pi.add_apply,Pi.add_apply]; ring
  unfold q tangent
  rw [lin,quad]
  ring

def sandwich (k : ℕ) (δ : ℝ) := ∀ s : Finset I, s.card ≤ k → ∀ x h : I → ℝ,
  let r := q G s (x+h) - q G s x - tangent G s x h
  (1-δ)/2 * e s h ≤ r ∧ r ≤ (1+δ)/2 * e s h
def upper (k : ℕ) (L : ℝ) := ∀ s : Finset I, s.card ≤ k → ∀ x h : I → ℝ,
  q G s (x+h) ≤ q G s x + tangent G s x h + L/2 * e s h

theorem recovery_descent (k : ℕ) (δ : ℝ) : bound G k δ ↔ sandwich G k δ := by
  constructor
  · intro H s hs x h
    have a : |error G s h| ≤ δ * e s h := H s hs h
    have u := abs_le.mp a
    dsimp only
    rw [expansion]
    constructor <;> linarith [u.1,u.2]
  · intro H s hs h
    have u := H s hs 0 h
    dsimp only at u
    rw [expansion] at u
    change |error G s h| ≤ δ * e s h
    exact abs_le.mpr ⟨by linarith [u.1],by linarith [u.2]⟩

theorem majorize (k : ℕ) (L : ℝ) :
    upper G k L ↔ ∀ s : Finset I, s.card ≤ k → ∀ h, error G s h ≤ (L-1)*e s h := by
  constructor
  · intro H s hs h
    linarith [H s hs 0 h,expansion G s 0 h]
  · intro H s hs x h
    linarith [H s hs h,expansion G s x h]

theorem from_sandwich (k : ℕ) (δ : ℝ) : sandwich G k δ → upper G k (1+δ) := by
  intro H s hs x h
  have v := H s hs x h
  dsimp only at v
  linarith [v.2]

-- Finite, non-normalized zero loss. An upper model alone gives no lower model.
theorem upper_only :
    upper (fun _ _ : Unit => (-1:ℝ)) 1 1 ∧
    ¬ sandwich (fun _ _ : Unit => (-1:ℝ)) 1 0 := by
  constructor
  · apply (majorize _ _ _).mpr
    intro s _ h
    have u : s = ∅ ∨ s = {()} := by
      by_cases p : () ∈ s
      · right; ext i; cases i; simp [p]
      · left; ext i; cases i; simp [p]
    rcases u with rfl|rfl
    · simp [error]
    · simp [error]; nlinarith [sq_nonneg (h ())]
  · intro H
    have a := (recovery_descent _ _ _).mpr H {()} (by simp) (fun _ => 1)
    norm_num [error] at a
end Descent

namespace Descent
open Isometry
variable {I : Type} (G : I → I → ℝ)
-- Real unit-vector form of the disjoint-block interaction estimate.
theorem polar (s : Finset I) (x y : I → ℝ) (symm : ∀ i j, G i j = G j i) :
    error G s (x+y) - error G s (x-y) = 4 * cross G s x y := by
  have id : error G s (x+y) - error G s (x-y) =
      2 * cross G s x y + 2 * cross G s y x := by
    unfold error cross
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [Pi.add_apply,Pi.add_apply,Pi.sub_apply,Pi.sub_apply];ring
  have eq : cross G s y x = cross G s x y := by
    unfold cross
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [symm j i];ring
  rw [id,eq];ring

theorem disjoint_unit (k : ℕ) (δ : ℝ) (H : bound G k δ)
    (symm : ∀ i j, G i j = G j i) (s : Finset I) (small : s.card ≤ k)
    (x y : I → ℝ) (dis : ∀ i ∈ s, x i*y i = 0) (ex : e s x = 1) (ey : e s y = 1) :
    |cross G s x y| ≤ δ := by
  have ep : e s (x+y) = e s x + e s y := by
    unfold e
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i h;rw [Pi.add_apply];nlinarith [dis i h]
  have em : e s (x-y) = e s x + e s y := by
    unfold e
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i h;rw [Pi.sub_apply];nlinarith [dis i h]
  have u : |error G s (x+y)| ≤ δ * e s (x+y) := H s small _
  have v : |error G s (x-y)| ≤ δ * e s (x-y) := H s small _
  rw [ep,ex,ey] at u
  rw [em,ex,ey] at v
  have a := abs_le.mp u
  have b := abs_le.mp v
  apply abs_le.mpr
  constructor <;> linarith [polar G s x y symm,a.1,a.2,b.1,b.2]
end Descent
