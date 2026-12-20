import MedianForward
open Finset RangeCert MedianBound

theorem corrected4584 {I F : Type} [Fintype I]
    [DecidableEq I] [AddCommGroup F]
    (A : (I → ℝ) →+ F) (K : Finset I)
    (x y : I → ℝ) (C : ℝ) (hc : 1 < C)
    (same : A y = A x)
    (opt : cost y univ ≤ cost x univ)
    (kernel : ∀ w, A w = 0 →
      C * cost w K ≤ cost w Kᶜ) :
    cost (x-y) univ ≤ rate C * cost x Kᶜ :=
  MedianBound.common A K x y C hc same opt kernel

theorem bound4584 {I F : Type} [Fintype I]
    [DecidableEq I] [AddCommGroup F]
    (A : (I → ℝ) →+ F) (K : Finset I)
    (x y : I → ℝ) (same : A y = A x)
    (opt : cost y univ ≤ cost x univ)
    (kernel : ∀ w, A w = 0 →
      3 * cost w K ≤ cost w Kᶜ) :
    cost (x-y) univ ≤ 4 * cost x Kᶜ := by
  have h := corrected4584 A K x y 3
    (by norm_num) same opt kernel
  simpa only [MedianBound.witness.2.1] using h

#print axioms corrected4584
#print axioms bound4584
