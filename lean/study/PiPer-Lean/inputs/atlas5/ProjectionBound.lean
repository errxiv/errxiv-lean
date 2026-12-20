import Hilbert
import Mathlib.Analysis.InnerProductSpace.PiL2
open scoped RealInnerProductSpace
namespace ProjectionBound
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
   (V : Submodule ℝ H) (z p : H) (m : ℝ)
def fitted := p ∈ V ∧ ∀ v ∈ V, ⟪z-p,v⟫ = 0
def all := ∀ v ∈ V, m ≤ ‖z-v‖ ^ 2
def cert := ∃ y : H, y ≠ 0 ∧ (∀ v ∈ V, ⟪y,v⟫ = 0) ∧ m*‖y‖^2 ≤ ⟪y,z⟫^2

theorem evaluate (f : fitted V z p) : all V z m → m ≤ ‖z-p‖^2 := fun h => h p f.1
theorem exhibit (f : fitted V z p) (pos : 0 < m) (b : m ≤ ‖z-p‖^2) : cert V z m := by
  have ne : z-p ≠ 0 := by
    intro t
    rw [t,norm_zero] at b
    linarith
  have a : ⟪z-p,z⟫ = ‖z-p‖^2 := by
    have e := real_inner_self_eq_norm_sq (z-p)
    rwa [inner_sub_right,f.2 p f.1,sub_zero] at e
  refine ⟨z-p,ne,f.2,?_⟩
  rw [a,pow_two (‖z-p‖^2)]
  exact mul_le_mul_of_nonneg_right b (sq_nonneg _)
theorem test : cert V z m → all V z m := by
  rintro ⟨y,n,h,b⟩ v u
  have c := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm y (z-v)) 2
  rw [sq_abs,inner_sub_right,h v u,sub_zero,mul_pow,mul_comm] at c
  exact le_of_mul_le_mul_right (b.trans c) (pow_pos (norm_pos_iff.mpr n) 2)

theorem minimize (f : fitted V z p) (v : H) (u : v ∈ V) : ‖z-p‖^2 ≤ ‖z-v‖^2 := by
  have a : z-v = (z-p)+(p-v) := by abel
  rw [a,norm_add_sq_real,f.2 _ (V.sub_mem f.1 u)]
  linarith [sq_nonneg ‖p-v‖]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →ₗ[ℝ] H) (W : Submodule ℝ E) (x : E) (δ : ℝ)
def embedded := ∀ w ∈ W, (1-δ)*‖x-w‖^2 ≤ ‖A x-A w‖^2 ∧ ‖A x-A w‖^2 ≤ (1+δ)*‖x-w‖^2

theorem strong (orth : ∀ w ∈ W, ⟪x,w⟫ = 0)
    (f : fitted (W.map A) (A x) p) (e : embedded A W x δ) (q : δ ≤ 1) :
    |‖A x-p‖^2-‖x‖^2| ≤ δ*‖x‖^2 := by
  obtain ⟨w,hw,rfl⟩ := f.1
  have a := (e w hw).1
  rw [norm_sub_sq_real,orth w hw] at a
  have b := (e 0 W.zero_mem).2
  rw [map_zero,sub_zero,sub_zero] at b
  have c := minimize _ _ _ f 0 (Submodule.zero_mem _)
  rw [sub_zero] at c
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr q) (sq_nonneg ‖w‖)]
theorem common (orth : ∀ w ∈ W, ⟪x,w⟫ = 0)
    (f : fitted (W.map A) (A x) p) (e : embedded A W x δ) (q : δ < 1) :
    |‖A x-p‖^2-‖x‖^2| ≤ δ/(1-δ)*‖x‖^2 := by
  apply (strong p A W x δ orth f e q.le).trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [le_div_iff₀ (sub_pos.mpr q)]
  nlinarith [sq_nonneg δ]

theorem lower (orth : ∀ w ∈ W, ⟪x,w⟫ = 0)
    (f : fitted (W.map A) (A x) p) (e : embedded A W x δ) (q : δ < 1) :
    (1-δ/(1-δ))*‖x‖^2 ≤ ‖A x-p‖^2 := by
  have h := (abs_le.mp (common p A W x δ orth f e q)).1
  linarith
end
end ProjectionBound
