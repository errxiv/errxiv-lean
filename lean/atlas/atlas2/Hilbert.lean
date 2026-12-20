import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean
open scoped RealInnerProductSpace

namespace RealSpace
variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
def Firm (P : E → E) := ∀ x y, ‖P x - P y‖^2 ≤ ⟪P x - P y, x-y⟫
def Lip (P : E → E) := ∀ x y, ‖P x-P y‖ ≤ ‖x-y‖
def Reflect (P : E → E) := Lip (fun x => (2:ℝ) • P x - x)
def Energy (P : E → E) := ∀ x y,
  ‖P x-P y‖^2 + ‖(x-P x)-(y-P y)‖^2 ≤ ‖x-y‖^2
def Complement (P : E → E) := Firm (fun x => x-P x)
def Mono (P : E → E) := ∀ x y, 0 ≤ ⟪P x-P y,(x-P x)-(y-P y)⟫
def Half (P : E → E) := ∃ T : E → E, Lip T ∧ ∀ x, (2:ℝ) • P x = x + T x
def Maximal (P : E → E) := Mono P ∧ ∀ a b : E,
  (∀ x, 0 ≤ ⟪a-P x,b-(x-P x)⟫) → ∃ z, a = P z ∧ b = z-P z

variable (P : E → E)
theorem reflect : Firm P ↔ Reflect P := by
  unfold Reflect Lip
  dsimp only
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),sub_sub_sub_comm,← smul_sub,
    norm_sub_sq_real ((2:ℝ) • (P x-P y)) (x-y),real_inner_smul_left,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  constructor <;> intro h <;> linarith
theorem energy : Firm P ↔ Energy P := by
  unfold Energy Firm
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  rw [sub_sub_sub_comm x (P x),norm_sub_sq_real (x-y) (P x-P y),real_inner_comm (P x-P y) (x-y)]
  constructor <;> intro h <;> linarith
theorem mono : Firm P ↔ Mono P := by
  unfold Firm Mono
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  rw [sub_sub_sub_comm x (P x),inner_sub_right (P x-P y) (x-y) (P x-P y),real_inner_self_eq_norm_sq,sub_nonneg]
theorem complement : Firm P ↔ Complement P := by
  unfold Complement
  rw [mono,mono]
  unfold Mono
  simp only [sub_sub_cancel]
  exact forall_congr' fun x => forall_congr' fun y => by rw [real_inner_comm]
theorem half : Reflect P ↔ Half P := by
  constructor
  · intro H
    exact ⟨fun x => (2:ℝ) • P x - x,H,fun x => by rw [add_comm,sub_add_cancel]⟩
  · rintro ⟨T,h,e⟩ x y
    dsimp only
    rw [e,e,add_sub_cancel_left,add_sub_cancel_left]
    exact h x y
theorem maximal : Mono P ↔ Maximal P := by
  refine ⟨fun h => ⟨h,?_⟩,And.left⟩
  intro a b h
  have e := h (a+b)
  rw [show b - (a+b-P (a+b)) = -(a-P (a+b)) by abel,inner_neg_right,
      real_inner_self_eq_norm_sq] at e
  have z : a-P (a+b)=0 := norm_eq_zero.mp (by nlinarith)
  refine ⟨a+b,sub_eq_zero.mp z,?_⟩
  rw [← sub_eq_zero.mp z,add_sub_cancel_left]
omit [InnerProductSpace ℝ E] in
theorem lip : Energy P → Lip P := by
  intro h x y
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (h x y)

structure Pair (E H : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  L : E →ₗ[ℝ] H
  R : H →ₗ[ℝ] E
  adj : ∀ x y, ⟪L x,y⟫ = ⟪x,R y⟫

variable (d : Pair E H)
def Contract := ∀ x, ‖d.L x‖ ≤ ‖x‖
def Adjoint := ∀ y, ‖d.R y‖ ≤ ‖y‖
def Preserve := ∀ T : H → H, Firm T → Firm (fun x => d.R (T (d.L x)))
def Gram := Firm (fun x => d.R (d.L x))
def AllLip := ∀ T : H → H, Lip T → Lip (fun x => d.R (T (d.L x)))
def GramLip := Lip (fun x => d.R (d.L x))

private theorem cancel {a b : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (h : a^2 ≤ a*b) : a ≤ b := by
  by_contra! bad
  nlinarith [mul_pos (show 0 < a by linarith) (sub_pos.mpr bad)]
theorem adjoint : Contract d ↔ Adjoint d := by
  constructor
  · intro h y
    apply cancel (norm_nonneg _) (norm_nonneg _)
    rw [← real_inner_self_eq_norm_sq,← d.adj]
    exact (le_trans (le_abs_self _) (abs_real_inner_le_norm _ _)).trans (mul_le_mul_of_nonneg_right (h _) (norm_nonneg _))
  · intro h x
    apply cancel (norm_nonneg _) (norm_nonneg _)
    rw [← real_inner_self_eq_norm_sq,d.adj,real_inner_comm]
    exact (le_trans (le_abs_self _) (abs_real_inner_le_norm _ _)).trans (mul_le_mul_of_nonneg_right (h _) (norm_nonneg _))
theorem preserve : Contract d → Preserve d := by
  intro h T ht x y
  dsimp only
  rw [← map_sub,real_inner_comm,← d.adj,map_sub d.L,real_inner_comm]
  exact (pow_le_pow_left₀ (norm_nonneg _) ((adjoint d).mp h _) 2).trans (ht _ _)
theorem testIdentity : Preserve d → Gram d := by
  intro h
  exact h id (fun x y => (real_inner_self_eq_norm_sq (x-y)).symm.le)
theorem gramBound : Gram d → GramLip d := lip _ ∘ (energy _).mp
theorem recover : GramLip d → Contract d := by
  intro h x
  have b := h x 0
  simp only [map_zero,sub_zero] at b
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,d.adj,pow_two]
  exact (le_trans (le_abs_self _) (abs_real_inner_le_norm _ _)).trans (mul_le_mul_of_nonneg_left b (norm_nonneg _))
theorem keepLip : Contract d → AllLip d := by
  intro h T ht x y
  dsimp only
  rw [← map_sub]
  refine ((adjoint d).mp h _).trans ((ht _ _).trans ?_)
  rw [← map_sub]
  exact h _
theorem testLip : AllLip d → GramLip d := fun h => h id (fun _ _ => le_rfl)
-- A bounded linear counterexample already on the real line.
noncomputable def twice : ℝ →ₗ[ℝ] ℝ := (2:ℝ) • LinearMap.id
noncomputable def examplePair : Pair ℝ ℝ := ⟨twice,twice,fun x y => by simp [twice];ring⟩
theorem failure : (∀ x, ‖examplePair.L x‖ ≤ 2*‖x‖) ∧ Firm (id : ℝ → ℝ) ∧ ¬ Gram examplePair := by
  refine ⟨fun x => ?_,fun x y => (real_inner_self_eq_norm_sq (x-y)).symm.le,?_⟩
  · simp [examplePair,twice,abs_mul]
  · intro h
    have e := h 1 0
    norm_num [examplePair,twice] at e
end RealSpace

namespace RealSpace
variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
def Resolves (P : E → E) := ∃ A : E → E → Prop,
  (∀ a b u v, A a b → A u v → 0 ≤ ⟪a-u,b-v⟫) ∧
  (∀ a b, (∀ u v, A u v → 0 ≤ ⟪a-u,b-v⟫) → A a b) ∧
  (∀ a b, A a b ↔ P (a+b) = a)
theorem resolvent (P : E → E) : Maximal P ↔ Resolves P := by
  constructor
  · intro h
    refine ⟨fun a b => ∃ z, a = P z ∧ b = z-P z,?_,?_,?_⟩
    · rintro _ _ _ _ ⟨x,rfl,rfl⟩ ⟨y,rfl,rfl⟩
      exact h.1 x y
    · intro a b k
      exact h.2 a b fun x => k _ _ ⟨x,rfl,rfl⟩
    · intro a b
      constructor
      · rintro ⟨x,rfl,rfl⟩
        rw [add_sub_cancel]
      · intro k
        exact ⟨a+b,k.symm,by rw [k,add_sub_cancel_left]⟩
  · rintro ⟨A,mon,_,r⟩
    apply (maximal P).mp
    have h (x : E) : A (P x) (x-P x) := (r _ _).mpr (by rw [add_sub_cancel])
    exact fun x y => mon _ _ _ _ (h x) (h y)

def Composite (d : Pair E H) (T : H → H) := Firm (fun x => d.R (T (d.L x)))
theorem compose (d : Pair E H) (T : H → H) : Preserve d → Firm T → Composite d T :=
  fun keep h => keep T h
end RealSpace
