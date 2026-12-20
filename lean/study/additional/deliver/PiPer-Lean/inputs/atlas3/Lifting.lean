import Smooth
open RealSpace Bridge
open scoped RealInnerProductSpace
namespace Lift
noncomputable section
variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (d : Pair E H) (κ : ℝ)

def tight := ∀ y, d.L (d.R y) = κ • y
def sectionRight := ∀ y, d.L (κ⁻¹ • d.R y) = y
def adjointNorm := ∀ y, ‖d.R y‖^2 = κ*‖y‖^2
def least := ∀ y, d.L (κ⁻¹ • d.R y) = y ∧
  ∀ x, d.L x = y → x ≠ κ⁻¹ • d.R y → ‖κ⁻¹ • d.R y‖^2 < ‖x‖^2
def candidate (P : H → H) (x : E) := x + κ⁻¹ • d.R (P (d.L x) - d.L x)
def recovers := ∀ (P : H → H) x, d.L (candidate d κ P x) = P (d.L x)
def constantTest := ∀ y, d.L (candidate d κ (fun _ => y) 0) = y
theorem sectionRule (p : 0 < κ) : tight d κ ↔ sectionRight d κ := by
  unfold sectionRight tight
  apply forall_congr'
  intro y
  rw [map_smul]
  exact ⟨fun e => by rw [e,inv_smul_smul₀ p.ne'],fun e => by simpa [smul_inv_smul₀ p.ne'] using congrArg (κ • ·) e⟩

theorem recoverRule : sectionRight d κ → recovers d κ := by
  intro a P x
  unfold candidate
  rw [map_add,a,add_sub_cancel]
theorem constRule : recovers d κ → constantTest d κ := fun a y => a (fun _ => y) 0
theorem sectionBack : constantTest d κ → sectionRight d κ := by
  intro h y
  simpa [candidate] using h y

theorem adjointRule : tight d κ ↔ adjointNorm d κ := by
  constructor
  · intro h y
    rw [← real_inner_self_eq_norm_sq,← d.adj,h,real_inner_smul_left,real_inner_self_eq_norm_sq]
  · intro h y
    have eq (z : H) : ⟪d.L (d.R y),z⟫ = ⟪κ • y,z⟫ := by
      have v := h (y+z)
      rw [map_add,norm_add_sq_real,norm_add_sq_real,h y,h z] at v
      rw [real_inner_smul_left,d.adj]
      linarith
    have t := eq (d.L (d.R y)-κ • y)
    have z : ‖d.L (d.R y)-κ • y‖^2 = 0 := by
      rw [← real_inner_self_eq_norm_sq,inner_sub_left,t,sub_self]
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))

theorem leastRule : sectionRight d κ ↔ least d κ := by
  refine ⟨?_,fun a y => (a y).1⟩
  intro h y
  refine ⟨h y,?_⟩
  intro x e ne
  let p := κ⁻¹ • d.R y
  have z : ⟪x-p,p⟫ = 0 := by
    rw [show p = κ⁻¹ • d.R y by rfl,real_inner_smul_right,← d.adj,map_sub,h,e,
        sub_self,inner_zero_left,mul_zero]
  have a := norm_add_sq_real (x-p) p
  rw [sub_add_cancel,z] at a
  have v := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (show x ≠ p from ne)))
  change ‖p‖^2 < ‖x‖^2
  linarith

/-- The scaled support inequality is enough, without requiring analytic subgradient calculus. -/
theorem formula (p : 0 < κ) (h : tight d κ) (f : H → ℝ) (P : H → H)
    (q : ∀ y, Supports (fun u => κ * f u) (P y) (y-P y)) (x : E) :
    Supports (fun u => f (d.L u)) (candidate d κ P x) (x-candidate d κ P x) := by
  have e := recoverRule _ _ ((sectionRule _ _ p).mp h) P x
  intro z
  simp only [e]
  have eq : x-candidate d κ P x = κ⁻¹ • d.R (d.L x - P (d.L x)) := by
    unfold candidate
    rw [← neg_sub (P (d.L x)) (d.L x),map_neg,smul_neg]
    abel
  rw [eq,real_inner_smul_left,real_inner_comm _ (d.R _),← d.adj,map_sub,e,real_inner_comm]
  have a := q (d.L x) (d.L z)
  rw [inv_mul_eq_div,← le_sub_iff_add_le', div_le_iff₀ p]
  dsimp only at a
  linarith

theorem identity (p : 0 < κ) (h : tight d κ) (f : H → ℝ) (P : H → H)
    (q : ∀ y, Supports (fun u => κ * f u) (P y) (y-P y))
    (R : E → E) (r : ∀ y, Supports (fun u => f (d.L u)) (R y) (y-R y)) :
    R = candidate d κ P := by
  funext x
  have t := (Smooth.identifies r _ _).mp (formula d κ p h f P q x)
  rwa [add_sub_cancel] at t
end
end Lift
