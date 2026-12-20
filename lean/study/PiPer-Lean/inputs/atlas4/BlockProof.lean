import Recovery
import TopP
open Blocks Set
namespace BlockProof
noncomputable section
variable {I E H : Type} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
def energy (x : I → E) := ∑ i, ‖x i‖^2
omit [DecidableEq I] [DecidableEq E] [NormedSpace ℝ E] in
theorem pos (x : I → E) (ne : x ≠ 0) : 0 < energy x := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp ne
  exact (pow_pos (norm_pos_iff.mpr h) 2).trans_le
    (Finset.single_le_sum (f:=fun j => ‖x j‖^2) (fun j _ => sq_nonneg _) (Finset.mem_univ _))
omit [DecidableEq I] [DecidableEq E] in
theorem scale (x : I → E) (r : ℝ) : energy (r • x) = r^2 * energy x := by
  simp [energy,Pi.smul_apply,norm_smul,mul_pow,Finset.mul_sum]
variable (A : (I → E) →L[ℝ] H) (k : ℕ)
abbrev addA := A.toLinearMap.toAddMonoidHom
def distinguish := Blocks.identifies (addA A) k
def kernel := Blocks.threshold (addA A) k
def decoder := ∃ D : H → (I → E), ∀ x, (supp x).card ≤ k → D (A x) = x
def lower := ∃ l : ℝ, 0 < l ∧ ∀ x, (supp x).card ≤ 2*k → l*energy x ≤ ‖A x‖^2
def window := ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ x, (supp x).card ≤ 2*k →
  l*energy x ≤ ‖A x‖^2 ∧ ‖A x‖^2 ≤ u*energy x
def stable := ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ x y, (supp x).card ≤ k → (supp y).card ≤ k →
  l*energy (x-y) ≤ ‖A x-A y‖^2 ∧ ‖A x-A y‖^2 ≤ u*energy (x-y)
theorem sparkRule : distinguish A k ↔ kernel A k := Blocks.spark _ _
omit [DecidableEq I] in
theorem decRule : decoder A k ↔ distinguish A k := Blocks.decoder (addA A) k
omit [DecidableEq I] in
theorem lowerRule : window A k → lower A k := by
  rintro ⟨l,_,p,_,h⟩
  exact ⟨l,p,fun x e => (h x e).1⟩
omit [DecidableEq I] in
theorem fromLower : lower A k → kernel A k := by
  rintro ⟨l,p,h⟩ x a n
  apply lt_of_not_ge
  intro b
  have w := h x b
  change A x = 0 at a
  rw [a,norm_zero,zero_pow (by decide : 2≠0)] at w
  exact not_le_of_gt (mul_pos p (pos x n)) w
theorem difference : window A k ↔ stable A k := by
  constructor
  · rintro ⟨l,u,p,q,h⟩
    refine ⟨l,u,p,q,?_⟩
    intro x y a b
    rw [← map_sub]
    apply h
    have sub : supp (x-y) ⊆ supp x ∪ supp y := by
      intro i hi
      by_contra no
      simp [Finset.mem_union,Blocks.mem] at no
      exact (Blocks.mem _ _).mp hi (by simp [no.1,no.2])
    have d := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    omega
  · rintro ⟨l,u,p,q,h⟩
    refine ⟨l,u,p,q,?_⟩
    intro x a
    obtain ⟨v,w,b,c,rfl⟩ := Blocks.split x k a
    rw [map_sub]
    exact h _ _ b c

def unique := ∀ s : Finset I, s.card ≤ k → Recovery.Unique (addA A) (fun _ v => ‖v‖) s
def gap := ∀ s : Finset I, s.card ≤ k → Recovery.NSP (addA A) (fun _ v => ‖v‖) s
def half := ∀ s : Finset I, s.card ≤ k → Recovery.BelowHalf (addA A) (fun _ v => ‖v‖) s
omit [DecidableEq E] in
theorem gapRule : unique A k ↔ gap A k :=
  forall_congr' fun s => imp_congr_right fun _ =>
    Recovery.recovery_iff _ _ s (fun _ => norm_zero) (fun _ => norm_neg) (fun _ => norm_sub_le)
omit [DecidableEq E] in
theorem halfRule : gap A k ↔ half A k :=
  forall_congr' fun s => imp_congr_right fun _ => Recovery.nsp_iff_belowHalf _ _ s
omit [DecidableEq I] in
theorem identify : unique A k → distinguish A k := by
  intro h x y u v e
  have fits (z : I → E) (i : I) (q : i ∉ supp z) : z i = 0 := by simpa [Blocks.mem] using q
  by_contra ne
  exact lt_asymm (h _ u x (fits x) y e.symm (Ne.symm ne)) (h _ v y (fits y) x e ne)
omit [NormedSpace ℝ E] in
theorem closed (k : ℕ) : IsClosed {x : I → E | (supp x).card ≤ 2*k} := by
  let small := Finset.univ.filter (fun s : Finset I => s.card ≤ 2*k)
  let Z (s : Finset I) := ⋂ i ∈ sᶜ, {x : I → E | x i = 0}
  have eq : {x : I → E | (supp x).card ≤ 2*k} = ⋃ s ∈ small,Z s := by
    ext x
    constructor
    · intro h
      apply mem_iUnion₂.mpr
      refine ⟨supp x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,?_⟩
      exact mem_iInter₂.mpr fun i hi => not_not.mp fun z =>
        Finset.mem_compl.mp hi ((Blocks.mem x i).mpr z)
    · intro h
      obtain ⟨s,hs,hz⟩ := mem_iUnion₂.mp h
      have sub : supp x ⊆ s := by
        intro i hi
        by_contra b
        exact ((Blocks.mem x i).mp hi) (mem_iInter₂.mp hz i (Finset.mem_compl.mpr b))
      exact (Finset.card_le_card sub).trans (Finset.mem_filter.mp hs).2
  rw [eq]
  exact isClosed_biUnion_finset fun s _ => isClosed_iInter fun i =>
    isClosed_iInter fun _ => isClosed_eq (continuous_apply i) continuous_const

variable [FiniteDimensional ℝ E]
theorem compactRule : kernel A k → window A k := by
  intro h
  let S := {x : I → E | ‖x‖ = 1 ∧ (supp x).card ≤ 2*k}
  letI := FiniteDimensional.proper_real (I → E)
  have cc : IsCompact S := by
    have eq : S = Metric.sphere 0 1 ∩ {x : I → E | (supp x).card ≤ 2*k} := by
      ext; simp [S,Metric.mem_sphere]
    rw [eq]
    exact (isCompact_sphere _ _).inter_right (closed _)
  let r := fun x : I → E => ‖A x‖^2 / energy x
  have nz (x : I → E) (v : x ∈ S) : x ≠ 0 := norm_ne_zero_iff.mp (v.1.trans_ne one_ne_zero)
  have d : Continuous (energy (I:=I) (E:=E)) :=
    continuous_finset_sum _ fun i _ => (continuous_apply i).norm.pow 2
  have rc : ContinuousOn r S := (A.continuous.norm.pow 2).continuousOn.div d.continuousOn
    fun x v => (pos _ (nz x v)).ne'
  have bounds : ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ ∀ x ∈ S, l ≤ r x ∧ r x ≤ u := by
    rcases S.eq_empty_or_nonempty with e|e
    · exact ⟨1,1,one_pos,one_pos,by simp [e]⟩
    obtain ⟨x,v,b⟩ := cc.exists_isMinOn e rc
    obtain ⟨y,_,t⟩ := cc.exists_isMaxOn e rc
    have good : A x ≠ 0 := fun z => (not_lt.mpr v.2) (h x z (nz x v))
    have p : 0 < r x := div_pos (pow_pos (norm_pos_iff.mpr good) _) (pos x (nz x v))
    exact ⟨_,_,p,p.trans_le (t v),fun _ e => ⟨b e,t e⟩⟩
  obtain ⟨l,u,p,q,b⟩ := bounds
  refine ⟨l,u,p,q,?_⟩
  intro x a
  by_cases e : x=0
  · simp [e,energy]
  have xp := norm_pos_iff.mpr e
  have v : ‖x‖⁻¹ • x ∈ S := by
    refine ⟨by simp [norm_smul,abs_of_pos xp,inv_mul_cancel₀ xp.ne'],?_⟩
    have sub : supp (‖x‖⁻¹ • x) ⊆ supp x := by
      intro i hi
      exact (Blocks.mem x i).mpr fun z => (Blocks.mem _ _).mp hi (by simp [z])
    exact (Finset.card_le_card sub).trans a
  have w := b _ v
  have eq : r (‖x‖⁻¹ • x) = r x := by
    unfold r
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr xp),mul_pow,scale,
      mul_div_mul_left _ _ (pow_ne_zero 2 (inv_pos.mpr xp).ne')]
  rw [eq] at w
  exact ⟨(le_div_iff₀ (pos x e)).mp w.1,(div_le_iff₀ (pos x e)).mp w.2⟩
end
end BlockProof
