import Isolated
open TraceValue Set Metric Filter Topology
namespace Wander
noncomputable section
def marks := Set.range (fun n : ℕ => 2*(n:ℝ))
def walk (n : ℕ) := infDist (Real.sqrt n) marks
def score (x : ℝ) := max (x-2) 0

theorem span (n : ℕ) : walk n ∈ Icc (0:ℝ) 2 := by
  refine ⟨infDist_nonneg,?_⟩
  let t := Real.sqrt n / 2
  have a := Nat.floor_le (show 0 ≤ t by unfold t; positivity)
  have b := Nat.lt_floor_add_one t
  refine (infDist_le_dist_of_mem (show 2*(⌊t⌋₊:ℝ) ∈ marks from ⟨_,rfl⟩)).trans ?_
  rw [Real.dist_eq,abs_le]
  unfold t at *
  constructor <;> linarith

theorem small : steps walk := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε p
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_gt_atTop ((1/ε)^2))] with n hn
  rw [Real.dist_eq _ 0,sub_zero,abs_of_nonneg dist_nonneg]
  have s : 1/ε < Real.sqrt n := by
    have h := Real.sqrt_le_sqrt (le_of_lt hn)
    rw [Real.sqrt_sq (by positivity)] at h
    exact h.lt_of_ne fun e => (ne_of_lt hn) (by rw [e,Real.sq_sqrt (by positivity)])
  have a := (lipschitz_infDist_pt marks).dist_le_mul (Real.sqrt (n+1:ℕ)) (Real.sqrt n)
  simp only [NNReal.coe_one,one_mul] at a
  apply lt_of_le_of_lt a
  rw [Real.dist_eq,Nat.cast_add,Nat.cast_one,abs_of_nonneg (sub_nonneg.mpr
    (Real.sqrt_le_sqrt (by linarith)))]
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ Real.sqrt (n+1:ℝ)+Real.sqrt n by positivity)
  rw [show ∀ u v : ℝ, (u-v)*(u+v) = u^2-v^2 from by intros; ring,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  have e := (div_lt_iff₀ p).mp s
  nlinarith [Real.sqrt_nonneg ((n:ℝ)+1)]

theorem zeros (n : ℕ) : walk ((2*n)^2) = 0 := by
  unfold walk
  rw [Nat.cast_pow,Real.sqrt_sq (by positivity)]
  apply infDist_zero_of_mem
  exact ⟨n,by push_cast; rfl⟩

theorem ones (n : ℕ) : walk ((2*n+1)^2) = 1 := by
  unfold walk
  rw [Nat.cast_pow,Real.sqrt_sq (by positivity)]
  push_cast
  apply le_antisymm
  · refine (infDist_le_dist_of_mem (show 2*(n:ℝ) ∈ marks from ⟨_,rfl⟩)).trans ?_
    simp [Real.dist_eq]
  · apply (le_infDist (Set.range_nonempty _)).mpr
    rintro _ ⟨k,rfl⟩
    dsimp only
    rw [Real.dist_eq,le_abs]
    rcases le_or_gt k n with h|h
    · left
      linarith [show (k:ℝ) ≤ n by exact_mod_cast h]
    · right
      linarith [show (n:ℝ)+1 ≤ k by exact_mod_cast h]

theorem unstable : ¬stops walk := by
  rintro ⟨z,h⟩
  have a : Tendsto (fun n : ℕ => (2*n)^2) atTop atTop :=
    tendsto_atTop_mono (fun n => (show n ≤ 2*n by omega).trans (Nat.le_self_pow (by decide) _)) tendsto_id
  have b : Tendsto (fun n : ℕ => (2*n+1)^2) atTop atTop :=
    tendsto_atTop_mono (fun n => (show n ≤ 2*n+1 by omega).trans (Nat.le_self_pow (by decide) _)) tendsto_id
  have v : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 z) := by
    simpa [Function.comp_def,zeros] using h.comp a
  have w : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 z) := by
    simpa [Function.comp_def,ones] using h.comp b
  exact zero_ne_one ((tendsto_nhds_unique tendsto_const_nhds v).trans
    (tendsto_nhds_unique w tendsto_const_nhds))

theorem counter : compact walk ∧ Continuous score ∧ steps walk ∧
    (∀ n, score (walk n) = 0) ∧ settles walk score ∧ ¬stops walk := by
  have a (n : ℕ) : score (walk n) = 0 := max_eq_right (sub_nonpos.mpr (span n).2)
  exact ⟨⟨_,isCompact_Icc,span⟩,by unfold score;fun_prop,small,a,⟨0,by
    simp only [Function.comp_def,a]; exact tendsto_const_nhds⟩,unstable⟩
end
end Wander
