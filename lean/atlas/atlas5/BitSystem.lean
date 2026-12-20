import HalfNoise
import Orders
open Finset Real
namespace BitSystem
noncomputable section
abbrev Label (r : ℕ) := {p : Fin r × Fin r // p.1 ≠ p.2}
abbrev Sample (r : ℕ) := (Fin r → Bool) × (Label r → Bool)
variable {r m : ℕ}

def toggle {I : Type} [DecidableEq I] (i : I) (u : I → Bool) :=
  Function.update u i (!u i)

theorem twice {I : Type} [DecidableEq I] (i : I) (u : I → Bool) :
    toggle i (toggle i u) = u := by
  ext j
  by_cases e : j = i
  · subst j;simp [toggle]
  · simp [toggle,Function.update_of_ne e]

def changeBit (i : Fin r) : Sample r ≃ Sample r where
  toFun t := (toggle i t.1,t.2)
  invFun t := (toggle i t.1,t.2)
  left_inv := by intro; simp [twice]
  right_inv := by intro; simp [twice]

def changeSign (i : Label r) : Sample r ≃ Sample r where
  toFun t := (t.1,toggle i t.2)
  invFun t := (t.1,toggle i t.2)
  left_inv := by intro; simp [twice]
  right_inv := by intro; simp [twice]

def ψ (i : Label r) (t : Sample r) : ℝ :=
  if t.1 i.val.1 = t.1 i.val.2 then 0 else if t.2 i then √2 else -√2

theorem bounded (i : Label r) (t : Sample r) : |ψ i t| ≤ √2 := by
  unfold ψ
  split
  · simp
  · split <;> simp [abs_of_nonneg (sqrt_nonneg _)]

theorem power (i : Label r) (t : Sample r) :
    ψ i t ^ 2 = if t.1 i.val.1 = t.1 i.val.2 then 0 else 2 := by
  unfold ψ
  split
  · norm_num
  · split <;> norm_num

theorem diagonal (i : Label r) :
    ∑ t : Sample r, ψ i t ^ 2 = (Fintype.card (Sample r):ℝ) := by
  have eq (t : Sample r) : ψ i (changeBit i.val.1 t)^2 + ψ i t ^ 2 = 2 := by
    rw [power,power]
    simp only [changeBit, Equiv.coe_fn_mk,toggle,Function.update_self,
      Function.update_of_ne (Ne.symm i.property)]
    cases t.1 i.val.1 <;> cases t.1 i.val.2 <;> norm_num
  have e := sum_congr (s₁:=univ) rfl (fun t _ => eq t)
  rw [sum_add_distrib,(changeBit i.val.1).sum_comp (fun t => ψ i t ^ 2),sum_const,
    card_univ,nsmul_eq_mul] at e
  linarith

theorem orth (i j : Label r) (h : i ≠ j) :
    ∑ t : Sample r, ψ i t * ψ j t = 0 := by
  have eq (t : Sample r) : ψ i (changeSign i t)*ψ j (changeSign i t) = -(ψ i t * ψ j t) := by
    simp only [ψ,changeSign,Equiv.coe_fn_mk,toggle,Function.update_self,
      Function.update_of_ne (Ne.symm h)]
    by_cases b : t.1 i.val.1 = t.1 i.val.2
    · simp [b]
    · by_cases c : t.1 j.val.1 = t.1 j.val.2
      · simp [c]
      · cases t.2 i <;> cases t.2 j <;> simp [b,c]
  have e := sum_congr (s₁:=univ) rfl (fun t _ => eq t)
  rw [(changeSign i).sum_comp (fun t => ψ i t * ψ j t),sum_neg_distrib] at e
  linarith

theorem system (i j : Label r) :
    (∑ t : Sample r, ψ i t * ψ j t) / (Fintype.card (Sample r):ℝ) =
      if i = j then 1 else 0 := by
  split
  · subst j
    simp_rw [← sq,diagonal]
    exact div_self (by positivity)
  · next h => simp [orth i j h]

end
end BitSystem
