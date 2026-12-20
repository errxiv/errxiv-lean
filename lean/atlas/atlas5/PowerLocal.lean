import PNorm
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
open Set Real Filter SmallP Sparse
open scoped Topology
namespace PowerLocal
noncomputable section

theorem tangent {p : ℝ} (h : 0 < p) (b : p < 1) (z : ℝ) (a : 0 < z) (e : z ≠ 1) :
    z^p < p*z + (1-p) := by
  have q := strictConvexOn_exp.2 (mem_univ (log z)) (mem_univ 0)
    (log_ne_zero_of_pos_of_ne_one a e) h (sub_pos.mpr b) (by ring)
  rw [rpow_def_of_pos a]
  simpa [smul_eq_mul,exp_log a,mul_comm] using q

theorem part {p : ℝ} (h : 0 < p) (b : p < 1) (x u : ℝ)
    (hu : |u| < |x|) (ne : u ≠ 0) :
    |x+u|^p + |x-u|^p < 2*|x|^p := by
  have px := (abs_nonneg u).trans_lt hu
  have a : 0 < |x+u| ∧ 0 < |x-u| ∧ |x+u| + |x-u| = 2*|x| ∧
      |x+u| ≠ |x| ∧ |x-u| ≠ |x| := by
    rcases le_total 0 x with s|s
    · rw [abs_of_nonneg s] at hu ⊢
      obtain ⟨v,w⟩ := abs_lt.mp hu
      rw [abs_of_pos (by linarith : 0 < x+u),abs_of_pos (by linarith : 0 < x-u)]
      refine ⟨by linarith,by linarith,by ring,?_,?_⟩ <;> intro t <;> exact ne (by linarith)
    · rw [abs_of_nonpos s] at hu ⊢
      obtain ⟨v,w⟩ := abs_lt.mp hu
      rw [abs_of_neg (by linarith : x+u < 0),abs_of_neg (by linarith : x-u < 0)]
      refine ⟨by linarith,by linarith,by ring,?_,?_⟩ <;> intro t <;> exact ne (by linarith)
  obtain ⟨l,r,e,t,w⟩ := a
  have A := tangent h b _ (div_pos l px) (mt (div_eq_one_iff_eq px.ne').mp t)
  have B := tangent h b _ (div_pos r px) (mt (div_eq_one_iff_eq px.ne').mp w)
  rw [div_rpow l.le px.le] at A
  rw [div_rpow r.le px.le] at B
  have eq : |x+u| / |x| + |x-u| / |x| = 2 := by rw [← add_div,e,mul_div_cancel_right₀ _ px.ne']
  rw [← div_lt_iff₀ (Real.rpow_pos_of_pos px p),add_div]
  linarith [congrArg (fun z => p*z) eq]

variable {I F : Type} [Fintype I] [AddCommGroup F] [Module ℝ F]
def cost (A : (I → ℝ) →ₗ[ℝ] F) (r : F → ℝ) (p γ : ℝ) (x : I → ℝ) :=
  r (A x) + γ * mass p x Finset.univ

theorem drop {p : ℝ} (h : 0 < p) (b : p < 1) (x v : I → ℝ) (ne : v ≠ 0)
    (fits : ∀ i, v i ≠ 0 → |v i| < |x i|) :
    mass p (x+v) Finset.univ + mass p (x-v) Finset.univ < 2*mass p x Finset.univ := by
  unfold mass
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_lt_sum
  · intro i _
    rcases eq_or_ne (v i) 0 with e|e
    · simp [e,two_mul]
    exact (part h b _ _ (fits _ e) e).le
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    exact ⟨i,Finset.mem_univ i,part h b _ _ (fits _ hi) hi⟩

variable (A : (I → ℝ) →ₗ[ℝ] F) (r : F → ℝ) {p γ : ℝ} (x : I → ℝ)
theorem independent (hp : 0 < p) (b : p < 1) (q : 0 < γ)
    (h : IsLocalMin (cost A r p γ) x) (v : I → ℝ) (ker : A v = 0)
    (rest : ∀ i, x i = 0 → v i = 0) : v = 0 := by
  by_contra ne
  have u : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 (0:I → ℝ)) := by
    simpa using (tendsto_id (x:=𝓝 (0:ℝ))).smul_const v |>.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have sm : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, (t • v) i ≠ 0 → |(t • v) i| < |x i| := by
    apply eventually_all.mpr
    intro i
    by_cases e : x i = 0
    · simp [rest i e]
    have f := ((continuous_apply i).tendsto (0:I → ℝ)).comp u
    filter_upwards [f.abs.eventually (gt_mem_nhds (show |(0:I → ℝ) i| < |x i| by simpa using abs_pos.mpr e))] with t ht
    exact fun _ => ht
  have plus : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by simpa using u.const_add x
  have minus : Tendsto (fun t : ℝ => x - t • v) (𝓝[>] 0) (𝓝 x) := by simpa using u.const_sub x
  obtain ⟨t,ht,hs,hl,hr⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and (sm.and ((plus.eventually h).and (minus.eventually h)))).exists
  change 0 < t at ht
  have e := drop hp b x (t • v) (smul_ne_zero ht.ne' ne) hs
  change cost A r p γ x ≤ cost A r p γ (x + t • v) at hl
  change cost A r p γ x ≤ cost A r p γ (x - t • v) at hr
  simp only [cost,map_add,map_sub,map_smul,ker,smul_zero,add_zero,sub_zero] at hl hr
  linarith [mul_lt_mul_of_pos_left e q]

theorem cardinal [Module.Finite ℝ F] (hp : 0 < p) (b : p < 1) (q : 0 < γ)
    (h : IsLocalMin (cost A r p γ) x) : (supp x).card ≤ Module.finrank ℝ F := by
  classical
  let e : (↥(supp x) → ℝ) →ₗ[ℝ] (I → ℝ) :=
    { toFun := fun z i => if hi : i ∈ supp x then z ⟨i,hi⟩ else 0
      map_add' := by intro z w;ext i;by_cases t : i ∈ supp x <;> simp [t]
      map_smul' := by intro a z;ext i;by_cases t : i ∈ supp x <;> simp [t] }
  have inj : Function.Injective (A.comp e) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro z hz
    have t := independent A r x hp b q h (e z) hz (by
      intro i hi
      have u : i ∉ supp x := fun v => (Sparse.mem _ _).mp v hi
      simp [e,u])
    funext i
    simpa [e,i.property] using congrFun t i.val
  simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective inj

end
end PowerLocal
