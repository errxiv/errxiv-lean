import Splitting
import Mathlib.Analysis.Normed.Module.FiniteDimension
open Filter Topology RealSpace

namespace Descent3
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (P : H → H) (f : Firm P) (x : ℕ → H) (step : ∀ i, x (i+1) = P (x i))
include f in
theorem continuous : Continuous P := by
  have L := lip P ((energy P).mp f)
  have v : LipschitzWith 1 P := LipschitzWith.of_dist_le_mul (fun a b => by
    simpa [dist_eq_norm] using L a b)
  exact v.continuous

include f step
theorem distances (z : H) (e : P z = z) : Antitone (fun n => ‖x n-z‖) := by
  apply antitone_nat_of_succ_le
  intro n
  have le := lip P ((energy P).mp f) (x n) z
  rwa [← step,e] at le

theorem drop (z : H) (e : P z = z) (n : ℕ) :
    ‖x (n+1)-z‖^2 + ‖x n-x (n+1)‖^2 ≤ ‖x n-z‖^2 := by
  have le := (energy P).mp f (x n) z
  rwa [← step,e,sub_self,sub_zero] at le

theorem budget (z : H) (e : P z = z) (n : ℕ) :
    (∑ i ∈ Finset.range n, ‖x i-x (i+1)‖^2) + ‖x n-z‖^2 ≤ ‖x 0-z‖^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith [drop P f x step z e n]

theorem residual (z : H) (e : P z = z) (n : ℕ) :
    (n+1:ℝ)*‖x n-x (n+1)‖^2 ≤ ‖x 0-z‖^2 := by
  have anti : Antitone (fun i => ‖x i-x (i+1)‖^2) := by
    apply antitone_nat_of_succ_le
    intro k
    have le := lip P ((energy P).mp f) (x k) (x (k+1))
    rw [← step (k+1),← step k] at le
    exact pow_le_pow_left₀ (norm_nonneg _) le 2
  have le := Finset.sum_le_sum (s:=Finset.range (n+1))
    (f:=fun _i => ‖x n-x (n+1)‖^2) (g:=fun i => ‖x i-x (i+1)‖^2)
      (fun i hi => anti (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at le
  exact le.trans ((le_add_of_nonneg_right (sq_nonneg _)).trans (budget P f x step z e (n+1)))

theorem cluster (z : H) (e : P z = z)
    (y : H) (φ : ℕ → ℕ) (up : StrictMono φ) (t : Tendsto (x ∘ φ) atTop (𝓝 y)) :
    P y = y ∧ Tendsto x atTop (𝓝 y) := by
  have anti := distances P f x step z e
  have conv := tendsto_atTop_ciInf anti ⟨0,by rintro _ ⟨i,rfl⟩;exact norm_nonneg _⟩
  have lhs := tendsto_nhds_unique (t.sub_const z).norm (conv.comp up.tendsto_atTop)
  have t' : Tendsto (fun n => x (φ n+1)) atTop (𝓝 (P y)) := by
    simp_rw [step]
    exact ((continuous P f).tendsto y).comp t
  have rhs := tendsto_nhds_unique (t'.sub_const z).norm
    (conv.comp ((tendsto_add_atTop_nat 1).comp up.tendsto_atTop))
  have eq : ‖P y-z‖ = ‖y-z‖ := rhs.trans lhs.symm
  have h := (energy P).mp f y z
  rw [e,eq,sub_self,sub_zero] at h
  have fy : P y = y := (sub_eq_zero.mp (norm_eq_zero.mp (show ‖y-P y‖ = 0 by nlinarith))).symm
  refine ⟨fy,Metric.tendsto_atTop.mpr ?_⟩
  intro ε pos
  obtain ⟨N,hn⟩ := Metric.tendsto_atTop.mp t ε pos
  refine ⟨φ N, fun i hi => ?_⟩
  have near := hn N le_rfl
  rw [dist_eq_norm] at near ⊢
  exact lt_of_le_of_lt (distances P f x step y fy hi) near

theorem convergence [FiniteDimensional ℝ H] (z : H) (e : P z = z) :
    ∃ y, P y = y ∧ Tendsto x atTop (𝓝 y) := by
  letI := FiniteDimensional.proper_real H
  have ball (i : ℕ) : x i ∈ Metric.closedBall z ‖x 0-z‖ := by
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact distances P f x step z e (Nat.zero_le i)
  obtain ⟨y,_,φ,h,t⟩ := (isCompact_closedBall _ _).tendsto_subseq ball
  exact ⟨y,cluster P f x step z e y φ h t⟩
end Descent3

namespace Split
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (d : Data H)
theorem finite [FiniteDimensional ℝ H] (ex : solvable d) (s r : ℕ → H)
    (u : ∀ t, s (t+1) = update d (s t) (r t))
    (v : ∀ t, r (t+1) = d.Q (s (t+1))) :
    ∃ z, fixD d z ∧ Tendsto s atTop (𝓝 z) ∧ Tendsto r atTop (𝓝 (d.Q z)) ∧ solved d (d.Q z) := by
  obtain ⟨p,e⟩ := (existence d).mp ex
  obtain ⟨z,h,t⟩ := Descent3.convergence (dr d) (firm d) (fun i => s (i+1)) (shift d s r u v) p e
  have a : Tendsto s atTop (𝓝 z) := (tendsto_add_atTop_iff_nat 1).mp t
  refine ⟨z,h,a,?_,(recover d _).mpr ⟨z,h,rfl⟩⟩
  apply (tendsto_add_atTop_iff_nat 1).mp
  simp_rw [v]
  exact ((Descent3.continuous _ (ofMonotone d.B d.Q d.bq d.bm)).tendsto z).comp t
end Split
