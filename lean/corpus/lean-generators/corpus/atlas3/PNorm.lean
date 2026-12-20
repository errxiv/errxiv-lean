import PLink
open Sparse
namespace SmallP
noncomputable section
variable {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (A : (I → ℝ) →L[ℝ] F) (k : ℕ)
def quasi (p : ℝ) (x : I → ℝ) := (mass p x Finset.univ)^(1/p)
def exactQ (p : ℝ) := ∀ x, (supp x).card ≤ k → ∀ y, A y = A x → y ≠ x → quasi p x < quasi p y
def eventualQ := early (exactQ A k)
omit [DecidableEq I] in
theorem normRule {p : ℝ} (hp : 0 < p) : exactP A k p ↔ exactQ A k p := by
  have n (x : I → ℝ) : 0 ≤ mass p x Finset.univ :=
    Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
  constructor
  · intro h x hx y hy ne
    exact Real.rpow_lt_rpow (n x) (h x hx y hy ne) (by positivity : 0 < 1/p)
  · intro h x hx y hy ne
    exact lt_of_not_ge fun b => not_le.mpr (h x hx y hy ne)
      (Real.rpow_le_rpow (n y) b (by positivity : 0 ≤ 1/p))
omit [DecidableEq I] in
theorem normAll : eventualExact A k ↔ eventualQ A k := by
  constructor <;> rintro ⟨b,hb,b1,q⟩
  · exact ⟨b,hb,b1,fun p hp ps => (normRule A k hp).mp (q p hp ps)⟩
  · exact ⟨b,hb,b1,fun p hp ps => (normRule A k hp).mpr (q p hp ps)⟩
end
end SmallP
