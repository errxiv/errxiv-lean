import Elastic
namespace Elastic
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
structure Fit (I J : Type) where
  a : J → I → ℝ
  b : J → ℝ
  w : ℝ
  r : ℝ
  wp : 0 ≤ w
  rp : 0 ≤ r
variable (p : Fit I J)
def mul (x : I → ℝ) (j : J) := ∑ i, p.a j i * x i
def energy (x : I → ℝ) :=
  (∑ j, (mul p x j - p.b j)^2/2) + ∑ i, (p.r*(x i)^2/2 + p.w*|x i|)
def corr (x : I → ℝ) (i : I) := (∑ j, p.a j i * (p.b j - mul p x j)) - p.r*x i
def model (x : I → ℝ) : Data I where
  x := x
  c := corr p x
  w := p.w
  pos := p.wp
  R h := (∑ j, (mul p h j)^2/2) + ∑ i, p.r * (h i)^2/2
  nonneg h := add_nonneg
    (Finset.sum_nonneg fun _ _ => by positivity)
    (Finset.sum_nonneg fun i _ => by have := p.rp; positivity)
  scale t h := by
    rw [mul_add,Finset.mul_sum,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      have s : mul p (fun i => t*h i) j = t * mul p h j := by
        unfold mul
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      rw [s]
      ring
    · exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem identity (x h : I → ℝ) : energy p (x+h) - energy p x = gap (model p x) h := by
  let c := fun j => (p.b j-mul p x j)*mul p h j
  have split : (∑ j, c j) = ∑ i, (∑ j, p.a j i * (p.b j - mul p x j)) * h i := by
    simp only [c,mul,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have loss : (∑ j, (mul p (x+h) j-p.b j)^2/2) =
      (∑ j, (mul p x j-p.b j)^2/2) + (∑ j, (mul p h j)^2/2) - ∑ j, c j := by
    rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have e : mul p (x+h) j = mul p x j + mul p h j := by
      simp [mul,mul_add,Finset.sum_add_distrib]
    rw [e];unfold c;ring
  have reg : (∑ i, (p.r*((x+h) i)^2/2 + p.w*|(x+h) i|)) =
      (∑ i, (p.r*(x i)^2/2 + p.w*|x i|)) + (∑ i, p.r * (h i)^2/2) +
      (∑ i, SparseQP.slack (corr p x) x h p.w i) + ∑ j, c j := by
    rw [split,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [SparseQP.slack,Pi.add_apply,corr]
    ring
  unfold energy gap
  rw [loss,reg]
  dsimp only [model]
  ring

def solves (x : I → ℝ) := ∀ y, energy p x ≤ energy p y
theorem reduction (x : I → ℝ) : solves p x ↔ optimal (model p x) := by
  constructor
  · intro a h
    rw [← identity]
    exact sub_nonneg.mpr (a _)
  · intro a y
    have e := a (y-x)
    rw [← identity,add_sub_cancel] at e
    exact sub_nonneg.mp e

variable [DecidableEq I]
theorem kkt (x : I → ℝ) : solves p x ↔ coordinate (model p x) := by
  rw [reduction,← coord,← boxRule]
  exact ⟨fun m => lineRule _ (restrict _ m),upper _⟩
end
end Elastic
