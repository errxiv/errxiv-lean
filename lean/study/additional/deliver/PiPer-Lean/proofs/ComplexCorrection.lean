import JointRequired
open Finset
open scoped ComplexConjugate InnerProductSpace
namespace PaperLab.ComplexCert
noncomputable section

variable {I F : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  (a : I → F) (S : Finset I)

def read (z : I → ℂ) : F := ∑ i, z i • a i
def restrict (z : I → ℂ) : F := ∑ i ∈ S, z i • a i
def size (v : I → ℂ) := Real.sqrt (∑ i ∈ S, ‖v i‖ ^ 2)
def gram (K : ℝ) := ∀ d : I → ℂ, ∃ u : I → ℂ,
    (∀ i ∈ S, ⟪a i,restrict a S u⟫_ℂ = d i) ∧ size S u ≤ K * size S d
def cross (c : ℝ) := ∀ i ∉ S, size S (fun j => ⟪a i,a j⟫_ℂ) ≤ c

/-- The coefficient L measures the price outside S of fitting arbitrary data on S. -/
def price (L : ℝ) := ∀ d : I → ℂ, ∃ f : F →ₗ[ℂ] ℂ,
    (∀ i ∈ S, f (a i) = d i) ∧ ∀ i ∉ S, ‖f (a i)‖ ≤ L * size S d

def phase (x : ℂ) := conj x / (‖x‖:ℂ)
def near (x : I → ℂ) (e q : ℝ) := ∃ f : F →ₗ[ℂ] ℂ,
    size S (fun i => phase (x i) - f (a i)) ≤ e ∧ ∀ i ∉ S, ‖f (a i)‖ ≤ q

def innerRow (x : F) : F →ₗ[ℂ] ℂ where
  toFun z := ⟪x,z⟫_ℂ
  map_add' _ _ := inner_add_right _ _ _
  map_smul' _ _ := inner_smul_right _ _ _

omit [Fintype I] [DecidableEq I] in
theorem estimate (u v : I → ℂ) :
    ‖∑ i ∈ S, u i * v i‖ ≤ size S u * size S v := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

omit [Fintype I] [DecidableEq I] in
theorem conjugate (d : I → ℂ) : size S (fun i => conj (d i)) = size S d := by
  simp [size]

omit [Fintype I] [DecidableEq I] in
theorem correction {K c : ℝ} (g : gram a S K) (off : cross a S c) :
    price a S (K*c) := by
  intro d
  obtain ⟨u,eq,h⟩ := g (fun i => conj (d i))
  rw [conjugate] at h
  refine ⟨innerRow (restrict a S u),fun i hi => ?_,fun i hi => ?_⟩
  · change ⟪restrict a S u,a i⟫_ℂ = d i
    rw [← inner_conj_symm,eq i hi,starRingEnd_apply,starRingEnd_apply,star_star]
  · change ‖⟪restrict a S u,a i⟫_ℂ‖ ≤ _
    rw [← inner_conj_symm,Complex.norm_conj,restrict,inner_sum]
    simp only [inner_smul_right]
    refine (estimate S u (fun j => ⟪a i,a j⟫_ℂ)).trans ?_
    rw [mul_right_comm K c (size S d)]
    exact mul_le_mul h (off i hi) (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans h)

omit [Fintype I] [DecidableEq I] in
theorem exactRow {x : I → ℂ} {L e q : ℝ} (h : price a S L) (pos : 0 ≤ L)
    (cert : near a S x e q) : ∃ w : F →ₗ[ℂ] ℂ,
    (∀ i ∈ S, w (a i) = phase (x i)) ∧ ∀ i ∉ S, ‖w (a i)‖ ≤ q+L*e := by
  obtain ⟨f,err,r⟩ := cert
  obtain ⟨u,t,b⟩ := h (fun i => phase (x i) - f (a i))
  refine ⟨f+u,fun i hi => ?_,fun i hi => ?_⟩
  · rw [LinearMap.add_apply,t i hi,add_sub_cancel]
  · rw [LinearMap.add_apply]
    exact (norm_add_le _ _).trans (add_le_add (r i hi) ((b i hi).trans (mul_le_mul_of_nonneg_left err pos)))

omit [Fintype I] [DecidableEq I] in
theorem phaseValue (z : ℂ) : z * phase z = (‖z‖:ℂ) := by
  by_cases h : z = 0
  · simp [h]
  have nonzero : (‖z‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
  rw [phase,← mul_div_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow,sq,mul_div_cancel_right₀ _ nonzero]

omit [Fintype I] [DecidableEq I] in
theorem phaseNorm (z : ℂ) : ‖phase z‖ ≤ 1 := by
  by_cases h : z = 0
  · simp [h,phase]
  rw [phase,norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_norm,div_self (norm_ne_zero_iff.mpr h)]

end
end PaperLab.ComplexCert
