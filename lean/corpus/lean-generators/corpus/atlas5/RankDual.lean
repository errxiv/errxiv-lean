import ShrinkMatrix
open scoped RealInnerProductSpace
open Finset SpectralFit
namespace Truncation
noncomputable section
variable {M N I : Type} [Fintype M] [Fintype N] [LinearOrder I] [Fintype I]
variable (P Q : BasisPair I M N) (a b : I → ℝ) (s : Finset I)

def top (i : I) := if i ∈ s then a i else 0
def low := shape b ∧ ∀ i ∉ s, b i = 0
def support (c : ℝ) := ∀ (R : BasisPair I M N) (e : I → ℝ), low e s →
    |⟪matrix P a,matrix R e⟫| ≤ c * ‖matrix R e‖
def oneSided (c : ℝ) := ∀ (R : BasisPair I M N) (e : I → ℝ), low e s →
    ⟪matrix P a,matrix R e⟫ ≤ c * ‖matrix R e‖
def budget (c : ℝ) := (∑ i ∈ s,a i^2) ≤ c^2

omit [Fintype I] in
theorem feasible (h : shape a) (p : Rearrange.initialSet s) : low (top a s) s := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i j e
    by_cases w : j ∈ s
    · simp only [top,if_pos w,if_pos (p _ w i e)];exact h.1 e
    · rw [top,if_neg w,top]
      split
      · exact h.2 i
      · exact le_rfl
  · intro i
    unfold top
    split
    · exact h.2 i
    · exact le_rfl
  · intro i hi
    simp [top,hi]

theorem energy : ‖matrix P (top a s)‖^2 = ∑ i ∈ s,a i^2 := by
  rw [SpectralFit.norm]
  simp [top,ite_pow,← sum_filter]

theorem same : ⟪matrix P a,matrix P (top a s)⟫ = ‖matrix P (top a s)‖^2 := by
  have h := sub_eq_zero.mp (aligned P a (top a s))
  rw [SpectralFit.norm,← h]
  apply sum_congr rfl
  intro i _
  unfold top
  split <;> simp [sq]

theorem onAxis (c d : I → ℝ) :
    ⟪matrix P c,matrix P d⟫ = ∑ i, c i * d i := by
  exact (sub_eq_zero.mp (aligned P c d)).symm

theorem estimate (h : shape a) (l : low b s) :
    |⟪matrix P a,matrix Q b⟫| ≤ ∑ i, a i*b i := by
  apply le_trans _ (Rearrange.rearrange (SpectralFit.D P Q)
    (by intros;unfold SpectralFit.D;positivity)
    (row _ _) (col _ _) a b h.1 l.1.1 h.2 l.1.2)
  rw [matrix,matrix,sum_inner]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [real_inner_smul_left,inner_sum,abs_mul,abs_of_nonneg (h.2 i)]
  apply mul_le_mul_of_nonneg_left _ (h.2 i)
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  rw [real_inner_smul_right,abs_mul,abs_of_nonneg (l.1.2 j),mul_comm (b j)]
  apply mul_le_mul_of_nonneg_right _ (l.1.2 j)
  unfold axis SpectralFit.D
  rw [product,abs_le]
  constructor
  · nlinarith [sq_nonneg (⟪P.l i,Q.l j⟫+⟪P.r i,Q.r j⟫)]
  · nlinarith [sq_nonneg (⟪P.l i,Q.l j⟫-⟪P.r i,Q.r j⟫)]

theorem normRule (h : shape a) (l : low b s) :
    |⟪matrix P a,matrix Q b⟫| ≤ ‖matrix P (top a s)‖ * ‖matrix Q b‖ := by
  have z : (∑ i, a i*b i) = ⟪matrix P (top a s),matrix P b⟫ := by
    rw [onAxis]
    apply sum_congr rfl
    intro i _
    by_cases e : i ∈ s
    · simp [top,e]
    · simp [l.2 i e]
  have n : ‖matrix Q b‖ = ‖matrix P b‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),SpectralFit.norm,SpectralFit.norm]
  rw [n]
  exact (estimate P Q a b s h l).trans (z.trans_le (real_inner_le_norm _ _))

theorem paired (h : shape a) (l : low b s) :
    |⟪matrix P a,matrix Q b⟫| ≤ ‖matrix Q b‖ * Real.sqrt (∑ i ∈ s,a i^2) := by
  rw [← energy P a s,Real.sqrt_sq (norm_nonneg _),mul_comm]
  exact normRule P Q a b s h l

theorem lower (h : shape a) (c : ℝ) (p : 0 ≤ c) (e : budget a s c) :
    support P a s c := by
  intro Q b t
  apply (normRule P Q a b s h t).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [← sq_le_sq₀ (norm_nonneg _) p,energy]
  exact e

theorem weaken (c : ℝ) : support P a s c → oneSided P a s c :=
  fun h _ _ t => (le_abs_self _).trans (h _ _ t)

theorem upper (h : shape a) (d : Rearrange.initialSet s) (c : ℝ) :
    oneSided P a s c → budget a s c := by
  intro v
  have e := v P _ (feasible a s h d)
  rw [same] at e
  rw [budget,← energy P a s]
  nlinarith [sq_nonneg (c-‖matrix P (top a s)‖)]
end
end Truncation
