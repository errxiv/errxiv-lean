import Recovery

namespace Controls
variable {ι F : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup F]

-- W2152374199, physical page 2, Theorem II.1 (attributed there to earlier work).
-- Real coordinates, one measurement vector.  The paper's MMV title is misleading
-- for purposes of classifying this particular statement.
theorem basis_pursuit (B : (ι → ℝ) →+ F) (S : Finset ι) :
    (∀ x : ι → ℝ, (∀ i, i ∉ S → x i = 0) →
      ∀ y : ι → ℝ, B y = B x → y ≠ x → (∑ i, |x i|) < ∑ i, |y i|) ↔
    (∀ h : ι → ℝ, B h = 0 → h ≠ 0 →
      (∑ i ∈ S, |h i|) < ∑ i ∈ Sᶜ, |h i|) := by
  simpa only [Recovery.Unique, Recovery.NSP, Recovery.mass, one_mul] using
    (Recovery.weighted S B (fun _ => 1) (fun _ => zero_le_one))

-- W2009006054, physical page 10, (8). Fixed point and arbitrary objective.
-- The strict inequality requires excluding the zero direction explicitly.
-- This does not prove the rank-decomposition assertion in Theorem 3.
variable {E : Type} [AddCommGroup E]
theorem pointwise (A : E →+ F) (f : E → ℝ) (x : E) :
    (∀ y, A y = A x → y ≠ x → f x < f y) ↔
    (∀ h, A h = 0 → h ≠ 0 → f x < f (x + h)) := by
  constructor
  · intro H h ha hn
    apply H
    · rw [map_add, ha, add_zero]
    · exact fun e => hn (add_left_cancel (e.trans (add_zero x).symm))
  · intro H y ha hn
    have h := H (y - x) (by rw [map_sub, ha, sub_self]) (sub_ne_zero.mpr hn)
    rwa [add_comm x, sub_add_cancel] at h

theorem zero_fails (A : E →+ F) (f : E → ℝ) (x : E) :
    ¬ (∀ h, A h = 0 → f x < f (x + h)) := by
  intro H
  have h := H 0 (map_zero A)
  rw [add_zero] at h
  exact (lt_irrefl _ h)

end Controls
