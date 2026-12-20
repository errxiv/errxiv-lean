import WidthCap
open Module Real MeasureTheory
namespace WidthCap
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (Y : Ω → Submodule ℝ (V n))
def close (v : V n) := {w | ∃ x ∈ Y w, ‖x‖ = 1 ∧ dist x v < 1/(n:ℝ)}
def uniform := ∀ v e : V n, ‖v‖ = 1 → ‖e‖ = 1 → μ.real (close Y v) = μ.real (close Y e)
def normOne (x : V n) := ∑ i, |x i|
def good (r : ℝ) := {w | ∀ x ∈ Y w, ‖x‖ = 1 → r ≤ normOne x}
theorem near (k : Fin n) (x : V n) (h : dist x (EuclideanSpace.single k 1) < 1/(n:ℝ)) :
    normOne x < 2 := by
  let e : V n := EuclideanSpace.single k 1
  have v : (∑ i, |e i|) = 1 := by
    rw [Finset.sum_eq_single k]
    · simp [e]
    · intro j _ ne
      simp [e,EuclideanSpace.single_apply,ne,Ne.symm ne]
    · simp
  have u : normOne x ≤ ∑ i, (dist x e + |e i|) := by
    apply Finset.sum_le_sum
    intro i _
    have q : |x i - e i| ≤ dist x e := by
      rw [dist_eq_norm,← Real.norm_eq_abs]
      exact PiLp.norm_apply_le (x-e) i
    exact (abs_sub_abs_le_abs_sub (x i) (e i) |>.trans q) |> sub_le_iff_le_add.mp
  rw [Finset.sum_add_distrib,v,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at u
  have p : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_le k.val).trans_lt k.isLt
  have b : (n:ℝ) * dist x e < 1 := (lt_div_iff₀' p).mp h
  linarith
theorem cap (m : ℕ) (lt : m < n) (d : ∀ w, n-m ≤ finrank ℝ (Y w))
    (u : uniform μ Y) (e : V n) (he : ‖e‖ = 1) :
    1 ≤ (1+2*(n:ℝ))^(m+1) * μ.real (close Y e) := by
  obtain ⟨U,hu⟩ := space (m+1) n lt
  haveI : Nontrivial U := Module.nontrivial_of_finrank_pos (by rw [hu];omega : 0 < finrank ℝ U)
  have p : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_le m).trans_lt lt
  let S := {x : U | ‖x‖ = 1}
  obtain ⟨s,hs,q,_,b⟩ := Nets.net (one_div_pos.mpr p) S
    (by intro x hx;rw [Metric.mem_closedBall,dist_zero_right];exact le_of_eq hx)
  rw [hu,one_div,div_inv_eq_mul] at b
  let G (x : U) := close Y x
  have all : (⋃ z ∈ s,G z) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro w
    have j : finrank ℝ (V n) < finrank ℝ U + finrank ℝ (Y w) := by
      rw [finrank_euclideanSpace_fin,hu];have := d w;omega
    obtain ⟨x,hx,hy,hz⟩ := Mesh.hits U (Y w) j
    obtain ⟨z,mz,vz⟩ := q ⟨x,hx⟩ hz
    exact Set.mem_iUnion₂.mpr ⟨z,mz,x,hy,hz,vz⟩
  have t := measureReal_biUnion_finset_le (μ := μ) s G
  rw [all,measureReal_univ_eq_one] at t
  have l : (∑ z ∈ s, μ.real (G z)) = ∑ _z ∈ s, μ.real (close Y e) :=
    Finset.sum_congr rfl (fun i hi => u i e (hs hi) he)
  rw [l,Finset.sum_const,nsmul_eq_mul] at t
  exact t.trans (mul_le_mul_of_nonneg_right b measureReal_nonneg)
theorem failure (m : ℕ) (lt : m < n) (d : ∀ w, n-m ≤ finrank ℝ (Y w))
    (u : uniform μ Y) {r : ℝ} (hr : 2 ≤ r) (mg : MeasurableSet (good Y r)) :
    1 ≤ (1+2*(n:ℝ))^(m+1) * (1 - μ.real (good Y r)) := by
  let k : Fin n := ⟨m,lt⟩
  have h : close Y (EuclideanSpace.single k 1) ⊆ (good Y r)ᶜ := by
    rintro w ⟨x,hx,q,b⟩ hw
    exact not_le.mpr (near k x b) (hr.trans (hw x hx q))
  have a := measureReal_mono (μ := μ) h
  rw [measureReal_compl mg,measureReal_univ_eq_one] at a
  exact le_trans (cap μ Y m lt d u _ (by simp)) (mul_le_mul_of_nonneg_left a (by positivity))
end
end WidthCap
