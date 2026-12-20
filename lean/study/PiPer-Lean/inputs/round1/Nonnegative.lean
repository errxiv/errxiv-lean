import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Tactic.Linarith

/- Two different domains of competitors. W2166207339 pp.2-4 and
   W1786681852 pp.1,3. All statements concern arbitrary finite real signals. -/
namespace Positive
variable {I F : Type} [Fintype I] [DecidableEq I] [AddCommGroup F]
variable (A : (I → ℝ) →+ F) (S : Finset I)

def cost (x : I → ℝ) := ∑ i, |x i|
def target (x : I → ℝ) := (∀ i, 0 ≤ x i) ∧ ∀ i, i ∉ S → x i = 0
def restricted : Prop := ∀ x, target S x → ∀ y, A y = A x →
  (∀ i, 0 ≤ y i) → y ≠ x → cost x < cost y
def free : Prop := ∀ x, target S x → ∀ y, A y = A x → y ≠ x → cost x < cost y
def determined : Prop := ∀ x, target S x → ∀ y, A y = A x → (∀ i, 0 ≤ y i) → y = x
def escapes : Prop := ∀ h, A h = 0 → h ≠ 0 → ∃ i, i ∉ S ∧ h i < 0
def signedGap : Prop := ∀ h, A h = 0 → h ≠ 0 →
  0 < ∑ i, if i ∈ S then h i else |h i|
def preserves : Prop := ∀ h, A h = 0 → ∑ i, h i = 0

omit [DecidableEq I] in
theorem restricted_of_free : free A S → restricted A S :=
  fun H x hx y ha _ hn => H x hx y ha hn

omit [DecidableEq I] in
theorem restricted_iff_determined (p : preserves A) :
    restricted A S ↔ determined A S := by
  constructor
  · intro H x hx y ha hy
    by_contra hn
    have e := p (y-x) (by rw [map_sub,ha,sub_self])
    simp only [Pi.sub_apply, Finset.sum_sub_distrib] at e
    have lt := H x hx y ha hy hn
    have c : ∀ z : I → ℝ, (∀ i, 0 ≤ z i) → cost z = ∑ i, z i := by
      intro z hz
      exact Finset.sum_congr rfl fun i _ => abs_of_nonneg (hz i)
    rw [c x hx.1, c y hy] at lt
    linarith
  · intro H x hx y ha hy hn
    exact (hn (H x hx y ha hy)).elim

omit [Fintype I] in
theorem determined_iff_escapes : determined A S ↔ escapes A S := by
  constructor
  · intro H h ha hn
    by_contra bad
    let x : I → ℝ := fun i => if i ∈ S then |h i| else 0
    have hx : target S x := by
      constructor
      · intro i; dsimp [x]; split
        · exact abs_nonneg _
        · exact le_rfl
      · intro i hi; simp [x,hi]
    have hy : ∀ i, 0 ≤ (x + h) i := by
      intro i
      by_cases hi : i ∈ S
      · simp only [Pi.add_apply,x,if_pos hi]
        linarith [neg_le_abs (h i)]
      · simpa [x, hi] using (le_of_not_gt fun lt => bad ⟨i,hi,lt⟩ : 0 ≤ h i)
    have eq := H x hx (x+h) (by rw [map_add,ha,add_zero]) hy
    exact hn (add_left_cancel (eq.trans (add_zero x).symm))
  · intro H x hx y ha hy
    by_contra hn
    obtain ⟨i,hi,neg⟩ := H (y-x) (by rw [map_sub,ha,sub_self]) (sub_ne_zero.mpr hn)
    rw [Pi.sub_apply,hx.2 i hi,sub_zero] at neg
    exact (not_lt_of_ge (hy i)) neg

theorem free_iff_signedGap : free A S ↔ signedGap A S := by
  constructor
  · intro H h ha hn
    let x : I → ℝ := fun i => if i ∈ S then |h i| else 0
    have hx : target S x := by
      constructor
      · intro i; dsimp [x]; split
        · exact abs_nonneg _
        · exact le_rfl
      · intro i hi; simp [x,hi]
    have lt := H x hx (x+h) (by rw [map_add,ha,add_zero])
      (fun e => hn (add_left_cancel (e.trans (add_zero x).symm)))
    have eq : cost (x+h) - cost x = ∑ i, if i ∈ S then h i else |h i| := by
      unfold cost
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [Pi.add_apply, abs_of_nonneg (hx.1 i)]
      by_cases hi : i ∈ S
      · rw [if_pos hi,abs_of_nonneg (show 0 ≤ x i + h i by
          simp only [x, if_pos hi]; linarith [neg_le_abs (h i)])]
        linarith
      · simp [x,hi]
    exact eq ▸ sub_pos.mpr lt
  · intro H x hx y ha hn
    have pos := H (y-x) (by rw [map_sub,ha,sub_self]) (sub_ne_zero.mpr hn)
    apply sub_pos.mp
    unfold cost
    rw [← Finset.sum_sub_distrib]
    refine lt_of_lt_of_le pos (Finset.sum_le_sum ?_)
    intro i _
    by_cases hi : i ∈ S
    · rw [if_pos hi,Pi.sub_apply,abs_of_nonneg (hx.1 i)]
      linarith [le_abs_self (y i)]
    · simp [hi, hx.2 i hi]

theorem escapes_to_gap (p : preserves A) : escapes A S → signedGap A S := by
  intro H h ha hn
  obtain ⟨j,hj,neg⟩ := H h ha hn
  rw [← p h ha]
  apply Finset.sum_lt_sum
  · intro i _
    split
    · exact le_rfl
    · exact le_abs_self _
  · exact ⟨j,Finset.mem_univ _,by rw [if_neg hj,abs_of_neg neg]; linarith⟩

theorem bridge (p : preserves A) : restricted A S ↔ free A S :=
  ⟨fun r => (free_iff_signedGap A S).mpr (escapes_to_gap A S p
    ((determined_iff_escapes A S).mp ((restricted_iff_determined A S p).mp r))),
   restricted_of_free A S⟩
end Positive

namespace Positive
noncomputable def exampleMap : (Fin 2 → ℝ) →+ ℝ where
  toFun x := x 0 - 2*x 1
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply]; linarith
noncomputable def original (i : Fin 2) : ℝ := if i = 0 then 1 else 0
noncomputable def rival (i : Fin 2) : ℝ := if i = 0 then 0 else -(1/2)

-- Every nonnegative target supported at 0 succeeds in the constrained problem.
theorem separation :
    restricted exampleMap {0} ∧ ¬ free exampleMap {0} ∧
    exampleMap original = exampleMap rival ∧ cost original = 1 ∧ cost rival = 1/2 := by
  have hr : restricted exampleMap {0} := by
    intro x hx y ha hy hn
    have h1 : x 1 = 0 := hx.2 1 (by simp)
    change y 0 - 2*y 1 = x 0 - 2*x 1 at ha
    have hp : 0 < y 1 := by
      by_contra bad
      have z : y 1 = 0 := le_antisymm (le_of_not_gt bad) (hy 1)
      apply hn
      apply funext
      rw [Fin.forall_fin_two]
      constructor <;> linarith
    rw [cost,cost,Fin.sum_univ_two,Fin.sum_univ_two,abs_of_nonneg (hx.1 0),
        abs_of_nonneg (hx.1 1),abs_of_nonneg (hy 0),abs_of_nonneg (hy 1)]
    linarith
  have eq : exampleMap original = exampleMap rival := by
    change original 0 - 2*original 1 = rival 0 - 2*rival 1
    simp [original,rival]
  have c : cost original = 1 := by simp [cost,Fin.sum_univ_two,original]
  have d : cost rival = 1/2 := by
    simp [cost,Fin.sum_univ_two,rival,abs_of_nonneg (show (0:ℝ) ≤ 1/2 by linarith)]
  refine ⟨hr,?_,eq,c,d⟩
  intro H
  have hx : target {0} original := by
    constructor
    · rw [Fin.forall_fin_two]; simp [original]
    · intro i hi; simp [original,show i ≠ 0 by simpa using hi]
  have ne : rival ≠ original := fun e => by rw [e,c] at d; linarith
  linarith [H original hx rival eq.symm ne]
end Positive
