import Hilbert
open scoped RealInnerProductSpace
namespace Bridge
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- Work with the scaled function and its scaled gradient.
def Supports (f : E → ℝ) (x u : E) := ∀ z, f x + ⟪u,z-x⟫ ≤ f z
def Upper (f : E → ℝ) (g : E → E) := ∀ x z,
  f z ≤ f x + ⟪g x,z-x⟫ + ‖z-x‖^2/2

theorem lower (f : E → ℝ) (g : E → E)
    (s : ∀ x, Supports f x (g x)) (u : Upper f g) (x y : E) :
    f y + ⟪g y,x-y⟫ + ‖g x-g y‖^2/2 ≤ f x := by
  let d := g x - g y
  have l := s y (x-d)
  have h := u x (x-d)
  rw [sub_right_comm, sub_self, zero_sub,inner_neg_right,norm_neg] at h
  rw [sub_right_comm,inner_sub_right] at l
  have e : ⟪g x,d⟫ - ⟪g y,d⟫ = ‖d‖^2 := by
    rw [← inner_sub_left]; exact real_inner_self_eq_norm_sq d
  change f y + ⟪g y,x-y⟫ + ‖d‖^2/2 ≤ f x
  linarith

theorem gradient (f : E → ℝ) (g : E → E)
    (s : ∀ x, Supports f x (g x)) (u : Upper f g) : RealSpace.Firm g := by
  intro x y
  have a := lower f g s u x y
  have b := lower f g s u y x
  rw [← neg_sub x y,inner_neg_right,norm_sub_rev (g y)] at b
  rw [inner_sub_left]
  linarith

theorem scale (g : E → E) (b : ℝ) (hb : 0 < b) :
    RealSpace.Firm (fun x => b • g x) ↔
      ∀ x y, b * ‖g x-g y‖^2 ≤ ⟪g x-g y,x-y⟫ := by
  unfold RealSpace.Firm
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  rw [← smul_sub, norm_smul,Real.norm_of_nonneg hb.le,real_inner_smul_left,mul_pow,
      pow_two b,mul_assoc,mul_le_mul_iff_of_pos_left hb]

theorem prox (f : E → ℝ) (P : E → E)
    (s : ∀ x, Supports f (P x) (x-P x)) : RealSpace.Firm P := by
  apply (RealSpace.mono P).mpr
  intro x y
  have a := s x (P y)
  have b := s y (P x)
  rw [← neg_sub (P x) (P y),inner_neg_right] at a
  rw [real_inner_comm,inner_sub_left]
  linarith

theorem fixed (f : E → ℝ) (P : E → E)
    (s : ∀ x, Supports f (P x) (x-P x)) (x : E) : P x = x ↔ ∀ z, f x ≤ f z := by
  constructor
  · intro h z
    have e := s x z
    simpa [h] using e
  · intro h
    have e := s x x
    rw [real_inner_self_eq_norm_sq] at e
    exact (sub_eq_zero.mp (norm_eq_zero.mp (show ‖x-P x‖ = 0 by nlinarith [h (P x)]))).symm

-- Works for arbitrary nested feasible test families, including rank and support restrictions.
theorem nesting {X : Type} (a b : Set X) (e : X → ℝ) (h : a ⊆ b) (r t : ℝ)
    (lo : IsLeast {d | ∀ x ∈ a, e x ≤ d} r)
    (hi : IsLeast {d | ∀ x ∈ b, e x ≤ d} t) : r ≤ t :=
  lo.2 (fun x hx => hi.1 x (h hx))

-- Costs are scaled by the same positive step. No convergence of an orbit is used.
theorem forwardBackward (f h : E → ℝ) (P g : E → E)
    (p : ∀ y, Supports f (P y) (y-P y)) (a : ∀ y, Supports h y (g y))
    (u : Upper h g) (x : E) :
    P (x-g x) = x ↔ ∀ z, f x + h x ≤ f z + h z := by
  constructor
  · intro fix z
    have e := p (x-g x) z
    rw [fix,sub_right_comm x,sub_self,zero_sub,inner_neg_left] at e
    linarith [a x z]
  · intro opt
    let y := P (x-g x)
    have e : f y + ⟪x-g x-y,x-y⟫ ≤ f x := p (x-g x) x
    rw [sub_right_comm x,inner_sub_left,real_inner_self_eq_norm_sq] at e
    have b := u x y
    rw [← neg_sub x y,inner_neg_right,norm_neg] at b
    have z : ‖x-y‖ = 0 := by nlinarith [opt y]
    exact (sub_eq_zero.mp (norm_eq_zero.mp z)).symm

open Lean Elab Command
run_cmd do
  for name in [`Bridge.forwardBackward,`Bridge.gradient,`Bridge.scale,`Bridge.prox,`Bridge.fixed,`Bridge.nesting] do
    let axs ← collectAxioms name
    unless axs.all (fun a => [`propext,`Quot.sound,`Classical.choice].contains a) do
      throwError "unapproved axioms {name}"
    IO.println s!"CHECK {name}"
end Bridge
