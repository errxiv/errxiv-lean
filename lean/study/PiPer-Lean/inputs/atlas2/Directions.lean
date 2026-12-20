import Connect
import Controls

namespace Atlas
open Uniform
variable {n : ℕ} {F : Type} [AddCommGroup F] (p : Model n F)
def direction := allS p fun S =>
  ∀ x : Fin n → ℝ, (∀ i, i ∉ S → x i = 0) →
    ∀ h, p.A h = 0 → h ≠ 0 → M Finset.univ x < M Finset.univ (x+h)
def noDescent := allS p fun S =>
  ∀ x : Fin n → ℝ, (∀ i, i ∉ S → x i = 0) →
    ∀ h, p.A h = 0 → M Finset.univ (x+h) ≤ M Finset.univ x → h = 0
theorem perturb : exactL1 p ↔ direction p := by
  apply forall_congr'
  intro S
  apply imp_congr_right
  intro _
  apply forall_congr'
  intro x
  apply imp_congr_right
  intro _
  simpa [Recovery.mass,ReverseTV.penalty,M] using
    Controls.pointwise p.A (M Finset.univ) x
theorem descent : direction p ↔ noDescent p :=
  ⟨fun H S s x hx h ha le => by
     by_contra hn;exact (not_lt_of_ge le) (H S s x hx h ha hn),
   fun H S s x hx h ha hn => lt_of_not_ge fun le => hn (H S s x hx h ha le)⟩

-- Positive rescalings of actual descent directions. No closure is taken.
theorem ray (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (ker : ∀ (t : ℝ), 0 < t → ∀ h, p.A (t • h) = 0 → p.A h = 0) :
    (∀ y, p.A y = p.A x → y ≠ x → f x < f y) ↔
    (∀ v, p.A v = 0 → (∃ (t : ℝ) (h : Fin n → ℝ), 0 < t ∧ v = t • h ∧ f (x+h) ≤ f x) → v = 0) := by
  rw [Controls.pointwise]
  constructor
  · rintro H _ ha ⟨t,h,ht,rfl,le⟩
    have z : h = 0 := by
      by_contra ne
      exact (not_lt_of_ge le) (H h (ker t ht h ha) ne)
    rw [z,smul_zero]
  · intro H h ha hn
    exact lt_of_not_ge fun le => hn (H h ha ⟨1,h,one_pos,(one_smul _ _).symm,le⟩)
end Atlas
