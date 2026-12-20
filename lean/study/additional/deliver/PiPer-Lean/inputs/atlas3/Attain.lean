import Extend
import Margin
open Uniform Atlas
namespace Fibres
noncomputable section
variable {n : ℕ}
abbrev V (n : ℕ) := Fin n → ℝ
def loss (x : V n) := M Finset.univ x

theorem zeroLoss {x : V n} (h : loss x ≤ 0) : x = 0 := by
  ext i
  have e : |x i| ≤ loss x := Finset.single_le_sum (f:=fun j => |x j|)
    (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  exact abs_nonpos_iff.mp (e.trans h)

variable {F : Type} [AddCommGroup F] (p : Model n F)
def attained := ∀ x, ∃ y, p.A y = p.A x ∧ ∀ z, p.A z = p.A x → loss y ≤ loss z

theorem minimizerRule (h : attained p) : minimizers p → minimumUnique p := by
  intro hm S hs x hx
  have tail : M Sᶜ x = 0 := Finset.sum_eq_zero fun i hi => by
    rw [hx i (Finset.mem_compl.mp hi),abs_zero]
  have uniq (y : V n) (eq : p.A y = p.A x)
      (best : ∀ z, p.A z = p.A x → loss y ≤ loss z) : y = x := by
    have z := hm S hs x y eq best
    rw [tail,mul_zero] at z
    exact sub_eq_zero.mp (zeroLoss z)
  obtain ⟨y,hy,b⟩ := h x
  refine ⟨?_,fun z hz best => uniq z hz (fun v hv => best v (hv.trans hz.symm))⟩
  have q := uniq y hy b
  subst y
  exact b

theorem minimizerExact (h : attained p) : minimizers p → exactL1 p :=
  fun a => (Atlas.perturb p).mpr ((Atlas.descent p).mpr
    ((Atlas.uniquelyBest p).mpr (minimizerRule p h a)))

section
variable {E : Type} [NormedAddCommGroup E] (r : Model n E)
theorem existsOpt (c : Continuous r.A) : attained r := by
  intro x
  letI := FiniteDimensional.proper_real (V n)
  have pos : 0 ≤ loss x := Uniform.nonneg _ _
  let D := Metric.closedBall (0:V n) (loss x) ∩ {y | r.A y = r.A x}
  have hc : IsCompact D := (isCompact_closedBall _ _).inter_right
    (isClosed_eq c continuous_const)
  have mem (z : V n) (e : r.A z = r.A x) (h : loss z ≤ loss x) : z ∈ D := by
    refine ⟨?_,e⟩
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg pos]
    intro i
    rw [Real.norm_eq_abs]
    exact (Finset.single_le_sum (f:=fun j => |z j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ i)).trans h
  have cl : Continuous (loss (n:=n)) := by
    unfold loss M
    exact continuous_finset_sum _ fun i _ => (continuous_apply i).abs
  obtain ⟨y,hy,b⟩ := hc.exists_isMinOn ⟨x,mem x rfl le_rfl⟩ cl.continuousOn
  refine ⟨y,hy.2,?_⟩
  intro z e
  by_cases h : loss z ≤ loss x
  · exact b (mem z e h)
  · exact (b (mem x rfl le_rfl)).trans (le_of_not_ge h)

theorem continuousRule (c : Continuous r.A) : minimizers r → exactL1 r :=
  minimizerExact r (existsOpt r c)
end
end
end Fibres
