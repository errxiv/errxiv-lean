import BitRepair
open Finset Real
namespace Sampling
noncomputable section
variable {X : Type} [Fintype X] (w : X → ℝ) (f : X → ℝ) (B δ : ℝ)
def gate (u : ℝ) {m : ℕ} (s : Fin m → X) :=
  exp (u * (total f s - m) - |u| * m * δ)
def fee {m : ℕ} (s : Fin m → X) :=
  gate f δ (δ/(4*B)) s + gate f δ (-(δ/(4*B))) s

omit [Fintype X] in
theorem pay {m : ℕ} (s : Fin m → X) (b : 0 < B) (d : 0 < δ)
    (e : δ * m < |total f s - m|) : 1 ≤ fee f B δ s := by
  let u := δ/(4*B)
  have p : 0 < u := by unfold u;positivity
  rcases lt_abs.mp e with h|h
  · refine le_trans (b:=gate f δ u s) ?_ (le_add_of_nonneg_right (exp_pos _).le)
    apply Real.one_le_exp_iff.mpr
    rw [abs_of_pos p]
    linarith [mul_lt_mul_of_pos_left h p]
  · refine le_trans (b:=gate f δ (-u) s) ?_ (le_add_of_nonneg_left (exp_pos _).le)
    apply Real.one_le_exp_iff.mpr
    rw [abs_neg,abs_of_pos p]
    linarith [mul_lt_mul_of_pos_left h p]

theorem rate (m : ℕ) (p : ∀ x, 0 ≤ w x) (h : ∑ x, w x = 1)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ B) (av : ∑ x, w x*f x = 1)
    (b : 0 < B) (d : δ < 1) (u : ℝ) (hu : |u| = δ/(4*B)) :
    (∑ s : Fin m → X, weight w s * gate f δ u s) ≤ exp (-(m:ℝ)*δ^2/(8*B)) := by
  have q : u*B ≤ 1/2 := by
    have t := mul_le_mul_of_nonneg_right (le_abs_self u) b.le
    rw [hu,show δ/(4*B)*B = δ/4 by field_simp; ring] at t
    linarith
  let c := -(u*m)-|u| *m*δ
  have eq (s : Fin m → X) : weight w s * gate f δ u s =
      (weight w s * exp (u * total f s))*exp c := by
    rw [gate,mul_assoc (weight w s),← exp_add]
    congr 2
    unfold c
    ring
  simp_rw [eq]
  rw [← sum_mul]
  apply (mul_le_mul_of_nonneg_right (joint w f B u m p h hf av q) (exp_pos c).le).trans
  rw [← exp_add,Real.exp_le_exp]
  have sq : u^2 = (δ/(4*B))^2 := by rw [← hu,sq_abs]
  apply le_of_eq
  unfold c
  rw [hu,sq]
  field_simp
  ring

theorem price (m : ℕ) (p : ∀ x, 0 ≤ w x) (h : ∑ x, w x = 1)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ B) (av : ∑ x, w x*f x = 1)
    (b : 0 < B) (d : 0 < δ) (l : δ < 1) :
    (∑ s : Fin m → X, weight w s * fee f B δ s) ≤ 2*exp (-(m:ℝ)*δ^2/(8*B)) := by
  have e : |δ/(4*B)| = δ/(4*B) := abs_of_pos (by positivity)
  simp only [fee,mul_add,sum_add_distrib,two_mul]
  exact add_le_add (rate w f B δ m p h hf av b l _ e)
    (rate w f B δ m p h hf av b l _ ((abs_neg _).trans e))
end
end Sampling
