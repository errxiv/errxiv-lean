import Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Function
open Set Filter Topology
namespace LoopProx
noncomputable section
def term (x : ℝ) := x^2/4
def cost (x : ℝ) := term x + term x
theorem regular : Continuous term ∧ ConvexOn ℝ univ term := by
  refine ⟨by unfold term;fun_prop,convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  simp only [term,smul_eq_mul]
  have p := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x-y))
  have t : a*x^2+b*y^2-(a*x+b*y)^2 = a*b*(x-y)^2 := by
    linear_combination -(a*x^2+b*y^2)*hab
  linarith
theorem coincide : (fun x => term x/(1/2)) = cost := by
  ext x;unfold term cost term;ring
theorem prox (r x : ℝ) : CalcProx.best cost r x ↔ x = r/2 := by
  constructor
  · intro h
    have a := h (r/2)
    unfold cost term at a
    nlinarith [sq_nonneg (x-r/2)]
  · rintro rfl z
    unfold cost term
    nlinarith [sq_nonneg (z-r/2)]
def printed (x z w : ℕ → ℝ) (r : ℝ) :=
  x 0 = r ∧ z 0 = r ∧ w 0 = r ∧ ∀ j, ∃ p q : ℝ,
    CalcProx.best (fun v => term v/(1/2)) (z j) p ∧
    CalcProx.best (fun v => term v/(1/2)) (w j) q ∧
    z (j+1) = z j + (2*((p+q)/2)-x j-p) ∧
    w (j+1) = w j + (2*((p+q)/2)-x j-q) ∧
    x (j+1) = x j + ((p+q)/2-x j)
def orbit (j : ℕ) : ℝ := 2*(1/2)^j
theorem run : printed orbit orbit orbit 2 := by
  unfold printed
  rw [coincide]
  refine ⟨by norm_num [orbit],by norm_num [orbit],by norm_num [orbit],fun j =>
    ⟨orbit j/2,orbit j/2,(prox _ _).mpr rfl,(prox _ _).mpr rfl,?_,?_,?_⟩⟩ <;>
    unfold orbit <;> rw [pow_succ] <;> ring
theorem drift (x z w : ℕ → ℝ) (r : ℝ) (h : printed x z w r) (j : ℕ) :
    x j = r*(1/2)^j ∧ z j = x j ∧ w j = x j := by
  induction j with
  | zero => simp [h.1,h.2.1,h.2.2.1]
  | succ j ih =>
    obtain ⟨p,q,a,b,c,d,e⟩ := h.2.2.2 j
    rw [coincide,prox] at a b
    rw [c,d,e,a,b,ih.2.1,ih.2.2,ih.1,pow_succ]
    exact ⟨by ring,by ring,by ring⟩
theorem gap : printed orbit orbit orbit 2 ∧ CalcProx.best cost 2 1 ∧
    Tendsto orbit atTop (𝓝 0) ∧ ¬ Tendsto orbit atTop (𝓝 1) := by
  have p := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have t : Tendsto orbit atTop (𝓝 0) := by simpa only [mul_zero] using p.const_mul 2
  exact ⟨run,(prox _ _).mpr (by norm_num),t,fun h => zero_ne_one (tendsto_nhds_unique t h)⟩
theorem alternative (p q z w : ℝ) : (z + (p+q)/2 - p) + (w + (p+q)/2 - q) = z+w := by ring
theorem stable (p q : ℝ) (hp : CalcProx.best cost 2 p) (hq : CalcProx.best cost 2 q) :
    2 + (p+q)/2-p = 2 ∧ 2 + (p+q)/2-q = 2 ∧ CalcProx.best cost 2 ((p+q)/2) := by
  rw [prox] at hp hq ⊢
  norm_num [hp,hq,prox]
end
end LoopProx
