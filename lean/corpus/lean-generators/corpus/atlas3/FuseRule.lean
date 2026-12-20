import Fused
open Proximal
namespace Fused
noncomputable section
variable {I J : Type} [Fintype I]
def value (f : (I → ℝ) → ℝ) (y x : I → ℝ) :=
  f x + ∑ i,(x i-y i)^2/2
def optimal (f : (I → ℝ) → ℝ) (y x : I → ℝ) :=
  ∀ z, value f y x ≤ value f y z
def addPenalty (f : (I → ℝ) → ℝ) (b : ℝ → ℝ) (z : I → ℝ) :=
  f z + ∑ i,b (z i)

theorem point (b P : ℝ → ℝ) (h : certificate b P) (x y z : ℝ) :
    b (P x)+(P x-y)^2/2 + (z+(x-P x)-y)^2/2 ≤
      b z+(z-y)^2/2 + (x-y)^2/2 := by linarith [h x z]

theorem transfer (f : (I → ℝ) → ℝ) (b P : ℝ → ℝ) (c : certificate b P)
    (sub : ∀ u v, f (u+v) ≤ f u + f v)
    (x y : I → ℝ) (hx : optimal f y x)
    (decomp : f x = f (P ∘ x)+f (x-P ∘ x)) :
    optimal (addPenalty f b) y (P ∘ x) := by
  intro z
  have e := hx (z + (x-P ∘ x))
  have t := Finset.sum_le_sum (s:=Finset.univ) fun i _ => point b P c (x i) (y i) (z i)
  simp only [Finset.sum_add_distrib] at t
  simp only [value,addPenalty,Pi.add_apply,Pi.sub_apply,Function.comp_apply] at e ⊢
  linarith [sub z (x-P ∘ x)]

variable [Fintype J] (g : Graph I J)
theorem compose (b P : ℝ → ℝ) (c : certificate b P)
    (x y : I → ℝ) (hx : optimal (tv g) y x) :
    optimal (addPenalty (tv g) b) y (P ∘ x) :=
  transfer _ b P c (subadd g) x y hx ((bridge P).mp (of_cert _ _ c) I J g x)

theorem lemmaA1 {a : ℝ} (h : 0 ≤ a) (x y : I → ℝ) (hx : optimal (tv g) y x) :
    optimal (addPenalty (tv g) (fun u => a*|u|)) y (fun i => sign (x i)*max (|x i|-a) 0) := by
  have e := compose g _ _ (threshold h) x y hx
  have eq : soft a ∘ x = fun i => sign (x i)*max (|x i|-a) 0 := funext fun i => formula h _
  rw [eq] at e
  exact e

theorem translate (d : ℝ) : certificate (fun t => d*t) (fun t => t-d) := by
  intro x z
  dsimp
  linarith
theorem shifted (d : ℝ) (x y : I → ℝ) (hx : optimal (tv g) y x) :
    optimal (addPenalty (tv g) (fun u => d*u)) y (fun i => x i-d) :=
  compose g _ _ (translate d) x y hx
end
end Fused
