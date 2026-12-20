import PairScale
open scoped RealInnerProductSpace
namespace CrossGram
noncomputable section
variable {U V K : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  (A : U →ₗ[ℝ] K) (B : V →ₗ[ℝ] K) (C : V →ₗ[ℝ] U) (d : ℝ)

def restrict := ∀ u v, |‖A u+B v‖^2 - (‖u‖^2+‖v‖^2)| ≤ d*(‖u‖^2+‖v‖^2)
def bound := ∀ u v, |⟪A u,B v⟫| ≤ d*‖u‖*‖v‖
def gram := ∀ v, ‖C v‖ ≤ d*‖v‖

theorem equivalent (p : 0 ≤ d) (adj : ∀ u v, ⟪u,C v⟫=⟪A u,B v⟫) :
    bound A B d ↔ gram C d := by
  constructor
  · intro h v
    rcases eq_or_ne (C v) 0 with z|z
    · rw [z,norm_zero];exact mul_nonneg p (norm_nonneg _)
    have w := h (C v) v
    rw [← adj,real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _)] at w
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr z)
    linarith
  · intro h u v
    rw [← adj]
    exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (h v) (norm_nonneg u)).trans_eq
      (by ring))

theorem infer (h : restrict A B d) : bound A B d := by
  intro u v
  by_cases x : u=0
  · simp [x]
  by_cases y : v=0
  · simp [y]
  let r := ‖u‖/‖v‖
  have p : 0 < r := div_pos (norm_pos_iff.mpr x) (norm_pos_iff.mpr y)
  have e : ‖r • v‖ = ‖u‖ := by
    rw [norm_smul,Real.norm_of_nonneg p.le,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr y)]
  have i := h u (r • v)
  have j := h u (-(r • v))
  rw [norm_add_sq_real,abs_le,e] at i
  rw [map_neg,← sub_eq_add_neg,norm_sub_sq_real,norm_neg,e,abs_le] at j
  have t : |⟪A u,B (r • v)⟫| ≤ d*‖u‖*‖r • v‖ := by
    rw [e,abs_le]
    constructor <;> linarith [i.1,i.2,j.1,j.2]
  rw [map_smul,real_inner_smul_right,abs_mul,abs_of_pos p,norm_smul,Real.norm_of_nonneg p.le] at t
  apply le_of_mul_le_mul_left _ p
  linarith

theorem common (adj : ∀ u v, ⟪u,C v⟫=⟪A u,B v⟫)
    (a : 0 ≤ d) (h : restrict A B d) : gram C d :=
  (equivalent A B C d a adj).mp (infer A B d h)
end
end CrossGram
