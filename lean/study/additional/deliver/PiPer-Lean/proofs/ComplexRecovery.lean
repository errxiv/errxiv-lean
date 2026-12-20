import ComplexCorrection
open Finset
open scoped ComplexConjugate InnerProductSpace
namespace PaperLab.ComplexCert
noncomputable section

variable {I F : Type} [Fintype I] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  (a : I → F) (S : Finset I)

def contained (x : I → ℂ) := ∀ i ∉ S, x i = 0
def cost (z : I → ℂ) := ∑ i, ‖z i‖
def unique (x : I → ℂ) := ∀ z, read a z = read a x → z ≠ x → cost x < cost z

theorem dualValue (f : F →ₗ[ℂ] ℂ) (z : I → ℂ) :
    (f (read a z)).re = ∑ i, (z i * f (a i)).re := by
  simp [read,Complex.re_sum]

theorem sameInput {L : ℝ} (h : price a S L) {z x : I → ℂ}
    (y : read a z = read a x) (cz : contained S z) (cx : contained S x) : z = x := by
  classical
  ext i
  by_cases hi : i ∈ S
  · obtain ⟨w,t,_⟩ := h (fun j => if j = i then 1 else 0)
    have p (u : I → ℂ) (cu : contained S u) : w (read a u) = u i := by
      rw [read,map_sum,sum_eq_single i]
      · simp [t i hi]
      · intro j _ ne
        by_cases sub : j ∈ S
        · simp [t j sub,ne]
        · simp [cu j sub]
      · simp
    exact (p _ cz).symm.trans ((congrArg w y).trans (p _ cx))
  · rw [cz i hi,cx i hi]

theorem pins {x z : I → ℂ} (cx : contained S x)
    (w : F →ₗ[ℂ] ℂ) (fit : ∀ i ∈ S, w (a i) = phase (x i)) (off : ∀ i ∉ S, ‖w (a i)‖ < 1)
    (y : read a z = read a x) (cheap : cost z ≤ cost x) : contained S z := by
  have eq : (w (read a z)).re = cost x := by
    rw [y,dualValue,cost]
    apply sum_congr rfl
    intro i _
    by_cases t : i ∈ S
    · rw [fit i t,phaseValue,Complex.ofReal_re]
    · simp [cx i t]
  have cap (j : I) : ‖w (a j)‖ ≤ 1 := by
    by_cases m : j ∈ S
    · rw [fit j m];exact phaseNorm _
    · exact (off j m).le
  intro i hi
  by_contra nz
  have better : (w (read a z)).re < cost z := by
    rw [dualValue,cost]
    apply Finset.sum_lt_sum
    · intro j _
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (cap j)
    · refine ⟨i,mem_univ i,(Complex.re_le_norm _).trans_lt ?_⟩
      rw [norm_mul]
      exact mul_lt_of_lt_one_right (norm_pos_iff.mpr nz) (off i hi)
  exact (not_lt_of_ge cheap) (eq ▸ better)

theorem recover {L e q : ℝ} {x : I → ℂ} (cx : contained S x)
    (priceBound : price a S L) (lp : 0 ≤ L) (cert : near a S x e q)
    (gap : q+L*e < 1) : unique a x := by
  obtain ⟨f,t,p⟩ := exactRow a S priceBound lp cert
  intro z y ne
  by_contra! cheap
  have cz := pins a S cx f t (fun i hi => (p i hi).trans_lt gap) y cheap
  exact ne (sameInput a S priceBound y cz cx)

/-- Covers complex competitors, and S may strictly contain the support.
    The Gram hypothesis acts on the full coordinate space indexed by S. -/
theorem blockLemma {x : I → ℂ} (cx : contained S x) (g : gram a S 2) (off : cross a S 1)
    (cert : near a S x (1/4) (1/4)) : unique a x :=
  recover a S cx (correction a S g off) (by norm_num) cert (by norm_num)

theorem wider {x : I → ℂ} {K c e q : ℝ} (cx : contained S x)
    (cap : 0 ≤ K*c) (g : gram a S K) (off : cross a S c)
    (cert : near a S x e q) (gap : q+(K*c)*e < 1) : unique a x :=
  recover a S cx (correction a S g off) cap cert gap

end
end PaperLab.ComplexCert
