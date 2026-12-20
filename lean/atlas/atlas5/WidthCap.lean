import MeshPlane
import Packing
open Module Real
namespace WidthCap
noncomputable section
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
theorem space (m n : ℕ) (le : m ≤ n) : ∃ U : Submodule ℝ (V n), finrank ℝ U = m := by
  let u : Fin n → V n := fun i => EuclideanSpace.single i 1
  have o : Orthonormal ℝ u := EuclideanSpace.orthonormal_single
  have h := o.comp (Fin.castLEEmb le) (Fin.castLEEmb le).injective
  exact ⟨_,(finrank_span_eq_card h.linearIndependent).trans (Fintype.card_fin _)⟩
def feasible (m n : ℕ) (r : ℝ) : Prop :=
  ∃ U : Submodule ℝ (V n), finrank ℝ U = m ∧
  ∀ x : V n, ‖x‖ ≤ 1 → ∃ y ∈ U, ∀ i, |x i - y i| ≤ r
def width (m n : ℕ) := sInf {r | 0 ≤ r ∧ feasible m n r}
theorem bounded (m n : ℕ) (le : m ≤ n) : width m n ≤ 1 := by
  refine csInf_le ⟨0,fun _ h => h.1⟩ ⟨zero_le_one,?_⟩
  obtain ⟨U,h⟩ := space m n le
  refine ⟨U,h,fun x hx => ⟨0,U.zero_mem,fun i => ?_⟩⟩
  simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x i).trans hx
def ratio (m n : ℕ) := √((1+log ((n:ℝ)/m))/m)
theorem large (m : ℕ) (p : 0 < m) (c : ℝ) (hc : 0 < c) :
    ∃ n : ℕ, m < n ∧ 1 < c * ratio m n := by
  have q : 0 < (m:ℝ) := by exact_mod_cast p
  obtain ⟨n,h⟩ := exists_nat_gt ((m:ℝ)*exp (m/c^2))
  have g := Real.one_lt_exp_iff.mpr (show (0:ℝ) < m/c^2 by positivity)
  have u : (m:ℝ) < n := by nlinarith
  have v := Real.log_lt_log (exp_pos _) ((lt_div_iff₀ q).mpr (by linarith : exp (m/c^2)*m < n))
  rw [Real.log_exp] at v
  have b := (div_lt_iff₀ (sq_pos_of_pos hc)).mp v
  refine ⟨n,by exact_mod_cast u,?_⟩
  unfold ratio
  rw [← div_lt_iff₀' hc]
  apply Real.lt_sqrt_of_sq_lt
  rw [div_pow,one_pow,div_lt_div_iff₀ (sq_pos_of_pos hc) q]
  nlinarith
theorem impossible (m : ℕ) (p : 0 < m) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, m < n → c * ratio m n ≤ width m n := by
  rintro ⟨c,hc,h⟩
  obtain ⟨n,lt,gt⟩ := large m p c hc
  exact (not_le.mpr gt) ((h n lt).trans (bounded m n lt.le))
end
end WidthCap
