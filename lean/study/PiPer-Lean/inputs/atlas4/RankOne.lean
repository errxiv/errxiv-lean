import Rearrange
open scoped RealInnerProductSpace
open Finset
namespace SpectralFit
noncomputable section
abbrev V (M : Type) := EuclideanSpace ℝ M
variable {M N I : Type} [Fintype M] [Fintype N] [LinearOrder I] [Fintype I]
def outer (u : V M) (v : V N) : V (M × N) := (WithLp.equiv 2 ((M × N) → ℝ)).symm (fun i => u i.1 * v i.2)

theorem product (u x : V M) (v y : V N) :
    ⟪outer u v,outer x y⟫ = ⟪u,x⟫ * ⟪v,y⟫ := by
  simp only [PiLp.inner_apply,Fintype.sum_prod_type]
  rw [sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp [outer]
  ring

structure BasisPair (I M N : Type) [Fintype M] [Fintype N] where
  l : I → V M
  r : I → V N
  left : Orthonormal ℝ l
  right : Orthonormal ℝ r

variable (P Q : BasisPair I M N)
def axis (i : I) := outer (P.l i) (P.r i)
def matrix (a : I → ℝ) := ∑ i, a i • axis P i
omit [Fintype I] in
theorem ortho : Orthonormal ℝ (axis P) := by
  rw [orthonormal_iff_ite]
  intro i j
  unfold axis
  rw [product,orthonormal_iff_ite.mp P.left,orthonormal_iff_ite.mp P.right]
  split <;> simp

theorem norm (a : I → ℝ) : ‖matrix P a‖^2 = ∑ i,a i^2 := by
  rw [← real_inner_self_eq_norm_sq,matrix,sum_inner]
  apply sum_congr rfl
  intro i _
  rw [real_inner_smul_left,(ortho P).inner_right_fintype,sq]

def D (i j : I) := (⟪P.l i,Q.l j⟫^2 + ⟪P.r i,Q.r j⟫^2)/2
omit [LinearOrder I] in
theorem col (j : I) : ∑ i, D P Q i j ≤ 1 := by
  have a := Orthonormal.sum_inner_products_le (s:=univ) (Q.l j) P.left
  have b := Orthonormal.sum_inner_products_le (s:=univ) (Q.r j) P.right
  simp only [Real.norm_eq_abs,sq_abs,Q.left.norm_eq_one,Q.right.norm_eq_one] at a b
  simp only [D,← sum_div,sum_add_distrib]
  linarith

omit [LinearOrder I] in
theorem row (i : I) : ∑ j, D P Q i j ≤ 1 := by
  convert col Q P i using 1
  exact sum_congr rfl fun j _ => by unfold D; rw [real_inner_comm (P.l _),real_inner_comm (P.r _)]

theorem traceBound (a b : I → ℝ) (ma : Antitone a) (mb : Antitone b)
    (na : ∀ i, 0 ≤ a i) (nb : ∀ j, 0 ≤ b j) :
    ⟪matrix P a,matrix Q b⟫ ≤ ∑ i,a i*b i := by
  apply le_trans _ (Rearrange.rearrange (D P Q) (by intros;unfold D;positivity)
    (row _ _) (col _ _) a b ma mb na nb)
  rw [matrix,matrix,sum_inner]
  apply sum_le_sum
  intro i _
  rw [real_inner_smul_left,inner_sum]
  apply mul_le_mul_of_nonneg_left _ (na i)
  apply sum_le_sum
  intro j _
  rw [real_inner_smul_right,mul_comm (b j)]
  apply mul_le_mul_of_nonneg_right _ (nb j)
  unfold axis D
  rw [product]
  nlinarith [sq_nonneg (⟪P.l i,Q.l j⟫-⟪P.r i,Q.r j⟫)]
end
end SpectralFit
