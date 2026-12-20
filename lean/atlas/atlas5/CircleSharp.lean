import BernsteinDisk
import Mathlib.Analysis.Calculus.MeanValue
open Finset Complex Metric Filter Set
open scoped Topology
namespace CircleGrid
noncomputable section
variable (n : ℕ) (c : ℕ → ℂ)
def peak (f : ℂ → ℂ) := sSup ((fun z => ‖f z‖) '' closedBall (0:ℂ) 1)
theorem supremum : peak (deriv (poly n c)) ≤ n*peak (poly n c) := by
  have cont : Continuous (poly n c) :=
    (show Differentiable ℂ (poly n c) from fun z => (derivative n c z).differentiableAt).continuous
  have cap := ((isCompact_closedBall (0:ℂ) 1).image cont.norm).bddAbove
  apply csSup_le
  · exact ⟨_,0,mem_closedBall_self (by norm_num),rfl⟩
  rintro _ ⟨z,hz,rfl⟩
  apply disk n c _ _ z (by simpa using hz)
  exact fun w hw => le_csSup cap ⟨w,by simp [hw],rfl⟩

variable (C : ℝ)
def cap (x : ℕ → ℂ) (M : ℝ) := ∀ w : ℂ, ‖w‖ = 1 → ‖poly n x w‖ ≤ M
def globe := ∀ x M, cap n x M → ∀ z : ℂ, ‖z‖ ≤ 1 → ‖deriv (poly n x) z‖ ≤ C*M
def interior := ∀ x M, cap n x M → ∀ z : ℂ, ‖z‖ < 1 → ‖deriv (poly n x) z‖ ≤ C*M
def chord := ∀ x M, cap n x M → ∀ z w : ℂ, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 →
    ‖poly n x z - poly n x w‖ ≤ C*M*‖z-w‖

theorem enough : (n:ℝ) ≤ C → globe n C := by
  intro h x M hx z hz
  have p : 0 ≤ M := (norm_nonneg _).trans (hx 1 norm_one)
  exact (disk _ _ _ hx z hz).trans (mul_le_mul_of_nonneg_right h p)

theorem along : globe n C → chord n C := by
  intro h x M hx z w hz hw
  apply (convex_closedBall (0:ℂ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun u _ => (derivative n x u).differentiableAt)
  · exact fun u hu => h x M hx u (by simpa using hu)
  · simpa using hw
  · simpa using hz

theorem localBound : chord n C → interior n C := by
  intro h x M hx z hz
  have hC : 0 ≤ C*M := by
    have t := h x M hx 1 0 (by simp) (by simp)
    rw [sub_zero,norm_one,mul_one] at t
    exact (norm_nonneg _).trans t
  rw [(derivative n x z).deriv]
  apply (derivative n x z).le_of_lip' hC
  have i : z ∈ ball (0:ℂ) 1 := by simpa using hz
  filter_upwards [isOpen_ball.mem_nhds i] with u hu
  exact h x M hx u z (by simpa using ball_subset_closedBall hu) hz.le

theorem close : interior n C → globe n C := by
  intro h x M hx z hz
  have f : deriv (poly n x) = slope n x := funext fun w => (derivative n x w).deriv
  have t : IsClosed {w | ‖deriv (poly n x) w‖ ≤ C*M} := by
    rw [f]
    exact isClosed_le (analytic n x).continuous.norm continuous_const
  have h' : ball (0:ℂ) 1 ⊆ {w | ‖deriv (poly n x) w‖ ≤ C*M} :=
    fun w hw => h x M hx w (by simpa using hw)
  apply closure_minimal h' t
  rw [closure_ball _ one_ne_zero]
  simpa using hz

def monoCoeff (k : ℕ) : ℂ := if k = n then 1 else 0
theorem mono : poly n (monoCoeff n) = fun z => z^n := by
  funext z
  simp [poly,monoCoeff,ite_mul]

theorem sharp : globe n C → (n:ℝ) ≤ C := by
  intro h
  have m : cap n (monoCoeff n) 1 := fun w hw => by rw [mono];simp [norm_pow,hw]
  have t := h _ _ m 1 norm_one.le
  rw [mono,(hasDerivAt_pow n (1:ℂ)).deriv] at t
  simpa using t
end
end CircleGrid
