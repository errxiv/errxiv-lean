import ComplexRecovery
open Finset
open scoped ComplexConjugate InnerProductSpace
namespace PaperLab.ComplexCert
noncomputable section

variable {I F : Type} [Fintype I] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  (a : I → F) (S : Finset I)

/-- The norm bound on the inverse on all support coordinates,
    expressed without assigning meaning to an inverse of a singular matrix. -/
def inverseOn (K : ℝ) :=
    ∀ d : I → ℂ, ∃ u : I → ℂ, (∀ i ∈ S, ⟪a i,restrict a S u⟫_ℂ = d i) ∧
      (∀ v : I → ℂ, (∀ i ∈ S, ⟪a i,restrict a S v⟫_ℂ = d i) → ∀ i ∈ S, u i = v i) ∧
      size S u ≤ K * size S d

omit [Fintype I] in
theorem injectSupport {K : ℝ} (g : gram a S K) (u v : I → ℂ)
    (eq : ∀ i ∈ S, ⟪a i,restrict a S u⟫_ℂ = ⟪a i,restrict a S v⟫_ℂ) :
    ∀ i ∈ S, u i = v i := by
  classical
  intro j hj
  obtain ⟨t,val,_⟩ := g (fun i => if i = j then 1 else 0)
  have identity (y : I → ℂ) : ⟪restrict a S t,restrict a S y⟫_ℂ = y j := by
    have r (i : I) (hi : i ∈ S) :
        ⟪restrict a S t,a i⟫_ℂ = if i = j then 1 else 0 := by
      rw [← inner_conj_symm,val i hi]
      split <;> simp
    conv_lhs => rhs;unfold restrict
    rw [inner_sum,sum_eq_single j]
    · rw [inner_smul_right,r j hj,if_pos rfl,mul_one]
    · intro i hi ne
      rw [inner_smul_right,r i hi,if_neg ne,mul_zero]
    · exact fun no => (no hj).elim
  rw [← identity u,← identity v]
  conv_lhs => lhs;unfold restrict
  conv_rhs => lhs;unfold restrict
  rw [sum_inner,sum_inner]
  exact sum_congr rfl fun i hi => by rw [inner_smul_left,inner_smul_left,eq i hi]

omit [Fintype I] in
theorem inverseTranslation (K : ℝ) : inverseOn a S K ↔ gram a S K := by
  constructor
  · intro h d
    obtain ⟨u,v,_,p⟩ := h d
    exact ⟨u,v,p⟩
  · intro g d
    obtain ⟨u,v,p⟩ := g d
    exact ⟨u,v,fun z h => injectSupport a S g u z (fun i hi => (v i hi).trans (h i hi).symm),p⟩

theorem realPhase (r : ℝ) : phase (r : ℂ) = (Fused.sign r : ℂ) := by
  simp only [phase,Complex.conj_ofReal,Complex.norm_real,Real.norm_eq_abs,Fused.sign]
  rcases lt_trichotomy r 0 with h|h|h
  · rw [if_pos h,abs_of_neg h,Complex.ofReal_neg,Complex.ofReal_neg,Complex.ofReal_one]
    have nz : (r:ℂ) ≠ 0 := by exact_mod_cast h.ne
    rw [div_neg_eq_neg_div,div_self nz]
  · simp [h]
  · rw [if_neg (not_lt.mpr h.le),if_pos h,abs_of_pos h,Complex.ofReal_one]
    exact div_self (by exact_mod_cast h.ne')

def realRow (v : I → ℝ) :=
    ∃ w : F →ₗ[ℂ] ℂ, ∀ i, w (a i) = (v i : ℂ)

def paperNear (x : I → ℝ) (e q : ℝ) :=
    ∃ v : I → ℝ, realRow a v ∧
      Noisy.norm2 S (fun i => v i - Fused.sign (x i)) ≤ e ∧
      ∀ i ∉ S, |v i| ≤ q

omit [Fintype I] in
theorem translateCert {x : I → ℝ} {e q : ℝ} (h : paperNear a S x e q) :
    near a S (fun i => x i) e q := by
  obtain ⟨v,⟨w,eq⟩,err,off⟩ := h
  refine ⟨w,?_,fun i hi => ?_⟩
  · have z : size S (fun i => phase (x i) - w (a i)) =
        Noisy.norm2 S (fun i => v i - Fused.sign (x i)) := by
      unfold size Noisy.norm2 Orders.E
      congr 1
      refine sum_congr rfl fun i _ => ?_
      simp only [realPhase,eq,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
      ring
    exact z.le.trans err
  · rw [eq,Complex.norm_real,Real.norm_eq_abs]
    exact off i hi

/-- Common deterministic reading of equations (18) and (19) in the archived PDF.
    The minimization is over ALL complex competitors. -/
theorem lemmaA9 {x : I → ℝ} (cx : ∀ i ∉ S, x i = 0)
    (inv : inverseOn a S 2) (corr : cross a S 1) (cert : paperNear a S x (1/4) (1/4)) :
    unique a (fun i => x i) :=
  blockLemma a S (fun i hi => by simp [cx i hi]) ((inverseTranslation a S _).mp inv) corr
    (translateCert a S cert)

end
end PaperLab.ComplexCert
