import PatchMetric
open scoped RealInnerProductSpace
open RealSpace
namespace Pullback
noncomputable section
variable {E H : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure Codec (E H : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  A : E →ₗ[ℝ] H
  S : H →ₗ[ℝ] E
  left : ∀ x, S (A x) = x

variable (d : Codec E H)
def P := d.A.comp d.S
def orth := ∀ y x, ⟪P d y,d.A x⟫ = ⟪y,d.A x⟫
def short := ∀ y, ‖P d y‖ ≤ ‖y‖
def least := ∀ y x, ‖y-P d y‖ ≤ ‖y-d.A x‖
def lipAll := ∀ T : H → H, Lip T → ∀ x y, ‖P d (T (d.A x))-P d (T (d.A y))‖ ≤ ‖d.A x-d.A y‖
def firmAll := ∀ T : H → H, Firm T → ∀ x y,
    ‖P d (T (d.A x))-P d (T (d.A y))‖^2 ≤ ⟪P d (T (d.A x))-P d (T (d.A y)),d.A x-d.A y⟫

theorem onRange (x : E) : P d (d.A x) = d.A x := by simp [P,d.left]

theorem vanish (a b : H) (h : ∀ t : ℝ, ‖a‖ ≤ ‖a + t • b‖) : ⟪a,b⟫ = 0 := by
  by_cases z : b = 0
  · simp [z]
  have pos := pow_pos (norm_pos_iff.mpr z) 2
  let t : ℝ := -⟪a,b⟫ / ‖b‖^2
  have u := pow_le_pow_left₀ (norm_nonneg _) (h t) 2
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at u
  have e : t * ‖b‖^2 = -⟪a,b⟫ := div_mul_cancel₀ _ pos.ne'
  have bnd : 0 ≤ t * ⟪a,b⟫ := by linarith [congrArg (fun v : ℝ => t*v) e]
  have mul := mul_nonneg bnd pos.le
  have v : ⟪a,b⟫^2 ≤ 0 := by linarith [congrArg (fun v : ℝ => ⟪a,b⟫*v) e]
  nlinarith

theorem shortOrth : short d → orth d := by
  intro h y x
  have k : P d (y-P d y) = 0 := by
    rw [map_sub,show P d (P d y) = P d y from onRange d (d.S y),sub_self]
  have t := vanish (d.A x) (y-P d y) (fun r => by
    have a := h (d.A x + r • (y-P d y))
    rw [map_add,map_smul,k,smul_zero,add_zero,onRange] at a
    exact a)
  rw [real_inner_comm,inner_sub_left] at t
  linarith

theorem leastOrth : least d → orth d := by
  intro h y x
  have t := vanish (y-P d y) (d.A x) (fun r => by
    have a := h y (d.S y - r • x)
    rw [map_sub,map_smul,sub_sub_eq_add_sub,add_sub_right_comm] at a
    exact a)
  rw [inner_sub_left] at t
  linarith

theorem orthLeast : orth d → least d := by
  intro h y x
  have a : ⟪y-P d y,P d y-d.A x⟫ = 0 := by
    rw [inner_sub_right,inner_sub_left,inner_sub_left]
    change ⟪y,d.A (d.S y)⟫ - ⟪P d y,d.A (d.S y)⟫ - _ = 0
    rw [h,h];ring
  have b := norm_add_sq_real (y-P d y) (P d y-d.A x)
  rw [sub_add_sub_cancel,a] at b
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith [sq_nonneg (‖P d y-d.A x‖)]

theorem projection : orth d → Firm (P d) := by
  intro h y z
  rw [← map_sub,real_inner_comm]
  exact le_of_eq (by
    rw [← real_inner_self_eq_norm_sq]
    exact h _ (d.S (y-z)))

theorem projected : Firm (P d) → short d := by
  intro h y
  simpa using RealSpace.lip _ ((RealSpace.energy _).mp h) y 0

theorem stable : short d → lipAll d := by
  intro h T a x y
  rw [← map_sub]
  exact (h _).trans (a _ _)
theorem firm : orth d → firmAll d := by
  intro h T a x y
  have u := projected d (projection d h)
  rw [← map_sub,← map_sub d.A,h]
  exact (pow_le_pow_left₀ (norm_nonneg _) (u _) _).trans (by rw [map_sub d.A]; exact a _ _)

theorem averaged (T : H → H) (h : Lip T) :
    ∃ U : H → H, Firm U ∧ ∀ z, (2:ℝ) • U z = z + T z := by
  let U := fun z => (2:ℝ)⁻¹ • (z+T z)
  have e : ∀ z, (2:ℝ) • U z = z + T z := fun z => by
    simp [U,smul_smul]
  exact ⟨U, (reflect U).mpr ((half U).mpr ⟨T,h,e⟩), e⟩

theorem firmToLip : firmAll d → lipAll d := by
  intro h T ht x y
  obtain ⟨U,hu,e⟩ := averaged T ht
  let a := fun x => P d (U (d.A x))
  have r (z : E) : P d (T (d.A z)) = (2:ℝ) • a z - d.A z := by
    dsimp only [a]
    rw [← map_smul,e,map_add,onRange,add_sub_cancel_left]
  rw [r,r,sub_sub_sub_comm,← smul_sub,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_sub_sq_real,real_inner_smul_left,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have b : ‖a x-a y‖^2 ≤ ⟪a x-a y,d.A x-d.A y⟫ := h U hu x y
  linarith

def probe (u : H) : H → H := fun z => ‖z‖ • (‖u‖⁻¹ • u)
theorem probeLip (u : H) (e : u ≠ 0) : Lip (probe u) := by
  intro a b
  have p := norm_pos_iff.mpr e
  rw [probe,probe,← sub_smul,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_of_nonneg
    (inv_nonneg.mpr p.le),inv_mul_cancel₀ p.ne',mul_one]
  exact abs_norm_sub_norm_le _ _

theorem necessary : lipAll d → short d := by
  intro h y
  by_cases z : y = 0
  · simp [z]
  by_cases v : P d y = 0
  · simp [v]
  have b := h (probe y) (probeLip y z) (d.S y) 0
  simp only [probe,map_zero,norm_zero,zero_smul,sub_zero,map_smul] at b
  change ‖‖P d y‖ • (‖y‖⁻¹ • P d y)‖ ≤ ‖P d y‖ at b
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))] at b
  have c := le_of_mul_le_mul_left
    (b.trans_eq (mul_one ‖P d y‖).symm) (norm_pos_iff.mpr v)
  simpa using (inv_mul_le_iff₀ (norm_pos_iff.mpr z)).mp c

theorem equivalent : short d ↔ orth d := ⟨shortOrth d,fun h => projected d (projection d h)⟩
theorem distance : short d ↔ least d := (equivalent d).trans ⟨orthLeast d,leastOrth d⟩
theorem contract : short d ↔ Firm (P d) := ⟨fun h => projection d (shortOrth d h),projected d⟩
theorem allFirm : short d ↔ firmAll d :=
  ⟨fun h => firm d (shortOrth d h),fun h => necessary d (firmToLip d h)⟩
theorem allLip : short d ↔ lipAll d := ⟨stable d,necessary d⟩

end
end Pullback
