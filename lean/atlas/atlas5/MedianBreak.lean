import MedianSharp
open Finset RangeCert
namespace MedianBound
noncomputable section
def rate (C : ℝ) := 2*(C+1)/(C-1)
theorem criterion (s k : ℕ) (hk : k ≤ s) (C : ℝ) (hc : 1 < C) :
    all s k (rate C) ↔ (2*(k:ℝ)-1)*C ≤ 4*(s:ℝ)+3-2*k := by
  have eq : all s k (rate C) ↔ limit s k (rate C) := by
    refine ⟨fun h => sharp s k hk _ (focus s k _ h),recover s k hk _ ?_⟩
    exact div_nonneg (by linarith) (by linarith)
  rw [eq,limit,rate,div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hc)]
  constructor <;> intro h <;> nlinarith

theorem family (s : ℕ) (p : 0 < s) :
    1 < 1 + 2/(s:ℝ) ∧ all s s (rate (1+2/s)) ∧ ¬ nullBound s s (1+2/s) := by
  have q : (0:ℝ) < s := by exact_mod_cast p
  have c : (1:ℝ) < 1 + 2/s := lt_add_of_pos_right _ (by positivity)
  refine ⟨c,?_,?_⟩
  · rw [criterion _ _ le_rfl _ c]
    field_simp
    rw [div_le_iff₀ q]
    nlinarith
  · rw [gap s s le_rfl,not_le,add_mul,div_mul_cancel₀ _ q.ne']
    linarith
theorem witness : 1 < (3:ℝ) ∧ rate 3 = 4 ∧ all 1 1 (rate 3) ∧
    ¬ nullBound 1 1 3 ∧ (∀ b : ℝ, 0 ≤ b → (all 1 1 b ↔ 3 ≤ b)) := by
  refine ⟨by norm_num,by norm_num [rate],?_,?_,fun b p => ?_⟩
  · rw [criterion _ _ le_rfl _ (by norm_num)]
    norm_num
  · rw [gap _ _ le_rfl]
    norm_num
  · have e : all 1 1 b ↔ limit 1 1 b :=
      ⟨fun h => sharp _ _ le_rfl _ (focus _ _ _ h), recover _ _ le_rfl _ p⟩
    rw [e]
    norm_num [limit]
end
end MedianBound
