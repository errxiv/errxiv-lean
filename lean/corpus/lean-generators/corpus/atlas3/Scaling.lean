import PNorm
import Shell
open Sparse Set SmallP Orders Noisy
namespace Scaling
noncomputable section
variable {I H : Type} [Fintype I] [DecidableEq I] [NormedAddCommGroup H] [NormedSpace ℝ H]
abbrev size (x : I → ℝ) := norm2 Finset.univ x
def shell (I : Type) [Fintype I] (k : ℕ) :=
  {x : I → ℝ | size x = 1 ∧ (supp x).card ≤ 2*k}
omit [DecidableEq I] in
theorem oneEntry (x : I → ℝ) (i : I) : |x i| ≤ size x := by
  apply le_of_sq_le_sq _ (Noisy.nonneg _ _)
  rw [sq_abs,square]
  exact Finset.single_le_sum (f:=fun j => (x j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

omit [DecidableEq I] in
theorem scaling (x : I → ℝ) (t : ℝ) : size (t • x) = |t| *size x := by
  unfold size norm2 E
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

omit [DecidableEq I] in
theorem zero : size (0:I → ℝ) = 0 := by simp [size,norm2,E]
omit [DecidableEq I] in
theorem positive (x : I → ℝ) (h : x ≠ 0) : 0 < size x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact lt_of_lt_of_le (abs_pos.mpr hi) (oneEntry x i)

theorem closed (k : ℕ) : IsClosed {x : I → ℝ | (supp x).card ≤ 2*k} := by
  let small := Finset.univ.filter (fun s : Finset I => s.card ≤ 2*k)
  let Z (s : Finset I) := ⋂ i ∈ sᶜ, {x : I → ℝ | x i = 0}
  have eq : {x : I → ℝ | (supp x).card ≤ 2*k} = ⋃ s ∈ small,Z s := by
    ext x
    constructor
    · intro h
      apply mem_iUnion₂.mpr
      refine ⟨supp x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,?_⟩
      exact mem_iInter₂.mpr fun i hi => not_not.mp fun z =>
        Finset.mem_compl.mp hi ((Sparse.mem x i).mpr z)
    · intro h
      obtain ⟨s,hs,hz⟩ := mem_iUnion₂.mp h
      have sub : supp x ⊆ s := by
        intro i hi
        by_contra b
        exact ((Sparse.mem x i).mp hi) (mem_iInter₂.mp hz i (Finset.mem_compl.mpr b))
      exact (Finset.card_le_card sub).trans (Finset.mem_filter.mp hs).2
  rw [eq]
  exact isClosed_biUnion_finset fun s _ => isClosed_iInter fun i =>
    isClosed_iInter fun _ => isClosed_eq (continuous_apply i) continuous_const

theorem compact (k : ℕ) : IsCompact (shell I k) := by
  letI := FiniteDimensional.proper_real (I → ℝ)
  have c : Continuous (size (I:=I)) :=
    (continuous_finset_sum _ fun i _ => (continuous_apply i).pow 2).sqrt
  apply (isCompact_closedBall (0:I → ℝ) 1).of_isClosed_subset
    ((isClosed_eq c (continuous_const (y:=(1:ℝ)))).inter (closed k))
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs]
  exact (oneEntry x i).trans_eq hx.1

variable (A : (I → ℝ) →L[ℝ] H) (k : ℕ)
def bounds := ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ x : I → ℝ, (supp x).card ≤ 2*k →
  l*size x ≤ ‖A x‖ ∧ ‖A x‖ ≤ u*size x
def fixedScale := ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ x : I → ℝ, (supp x).card ≤ 2*k →
  (1-δ)*size x ≤ ‖A x‖ ∧ ‖A x‖ ≤ (1+δ)*size x
def scalable := ∃ t : ℝ, 0 < t ∧ fixedScale (t • A) k

theorem fromKernel : spark A k → bounds A k := by
  intro h
  have c : ∃ l u : ℝ, 0<l ∧ 0<u ∧ ∀ x ∈ shell I k, l ≤ ‖A x‖ ∧ ‖A x‖ ≤ u := by
    rcases (shell I k).eq_empty_or_nonempty with e|ne
    · exact ⟨1,1,zero_lt_one,zero_lt_one,by simp [e]⟩
    obtain ⟨x,hx,l⟩ := (compact k).exists_isMinOn ne A.continuous.norm.continuousOn
    obtain ⟨y,hy,u⟩ := (compact k).exists_isMaxOn ne A.continuous.norm.continuousOn
    have p : 0 < ‖A x‖ := by
      apply norm_pos_iff.mpr
      intro a
      have nx : x ≠ 0 := by intro z;have g := hx.1;rw [z,zero] at g;norm_num at g
      exact (not_lt.mpr hx.2) (h x a nx)
    exact ⟨_,_,p,p.trans_le (u hx),fun z hz => ⟨l hz,u hz⟩⟩
  obtain ⟨l,u,lp,up,ok⟩ := c
  refine ⟨l,u,lp,up,?_⟩
  intro x hx
  by_cases e : x=0
  · simp [e,zero]
  have p := positive x e
  have z : (size x)⁻¹ • x ∈ shell I k := by
    constructor
    · rw [scaling,abs_of_pos (inv_pos.mpr p),inv_mul_cancel₀ p.ne']
    · have su : supp ((size x)⁻¹ • x) ⊆ supp x := by
        intro i hi
        exact (Sparse.mem x i).mpr fun q => ((Sparse.mem _ _).mp hi) (by simp [q])
      exact (Finset.card_le_card su).trans hx
  have b := ok _ z
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),
      le_inv_mul_iff₀ p,inv_mul_le_iff₀ p] at b
  exact ⟨by linarith [b.1],by linarith [b.2]⟩
end
end Scaling
