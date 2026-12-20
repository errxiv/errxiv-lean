import Sparse
import Nonnegative

namespace Cross
open Positive Sparse
variable {I F : Type} [Fintype I] [DecidableEq I] [AddCommGroup F]
variable (A : (I → ℝ) →+ F) (k : ℕ)

noncomputable def negs (h : I → ℝ) := Finset.univ.filter (fun i => h i < 0)
def countNeg := ∀ h, A h = 0 → h ≠ 0 → k < (negs h).card

theorem count_iff : countNeg A k ↔ ∀ S : Finset I, S.card ≤ k → determined A S := by
  constructor
  · intro H S hs
    apply (determined_iff_escapes A S).mpr
    intro h ha hn
    by_contra bad
    have sub : negs h ⊆ S := by
      intro i hi
      by_contra no
      exact bad ⟨i,no,(Finset.mem_filter.mp hi).2⟩
    exact (not_lt_of_ge ((Finset.card_le_card sub).trans hs)) (H h ha hn)
  · intro H h ha hn
    by_contra bad
    obtain ⟨i,hi,lt⟩ := (determined_iff_escapes A _).mp
      (H (negs h) (le_of_not_gt bad)) h ha hn
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i,lt⟩)

theorem count_free (p : preserves A) :
    countNeg A k ↔ ∀ S : Finset I, S.card ≤ k → free A S := by
  rw [count_iff]
  exact forall_congr' fun S => imp_congr_right fun _ =>
    (restricted_iff_determined A S p).symm.trans (bridge A S p)

theorem count_identifies : countNeg A k → identifies A k := by
  intro H
  apply (spark A k).mpr
  intro h ha hn
  have pos := H (-h) (by rw [map_neg,ha,neg_zero]) (neg_ne_zero.mpr hn)
  have neg := H h ha hn
  have dis : Disjoint (negs h) (negs (-h)) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have a := (Finset.mem_filter.mp hi).2
    have b := (Finset.mem_filter.mp hj).2
    rw [Pi.neg_apply] at b
    linarith
  have sub : negs h ∪ negs (-h) ⊆ supp h := by
    intro i hi
    apply (mem h i).mpr
    intro e
    rcases Finset.mem_union.mp hi with a|b
    · exact (ne_of_lt (Finset.mem_filter.mp a).2) e
    · exact (ne_of_lt (Finset.mem_filter.mp b).2) (by simp [e])
  have bd := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis] at bd
  omega

-- Counterexample even when the first measurement is the total sum.
noncomputable def B : (Fin 3 → ℝ) →+ (ℝ × ℝ) where
  toFun x := (∑ i, x i, x 1 - x 2)
  map_zero' := by simp
  map_add' x y := by
    apply Prod.ext
    · simp [Finset.sum_add_distrib]
    · simp; linarith

theorem boundary : preserves B ∧ identifies B 1 ∧ ¬ free B {0} := by
  have p : preserves B := fun _ ha => congrArg Prod.fst ha
  refine ⟨p,(spark B 1).mpr ?_,?_⟩
  · intro h ha hn
    have e : h 1 - h 2 = 0 := congrArg Prod.snd ha
    have s : h 0 + (h 1 + h 2) = 0 := by
      simpa [Fin.sum_univ_succ,Fin.sum_univ_two] using p h ha
    have a : h 1 ≠ 0 := by
      intro z
      apply hn
      funext i
      revert i
      rw [Fin.forall_fin_succ,Fin.forall_fin_two]
      change h 0 = 0 ∧ h 1 = 0 ∧ h 2 = 0
      exact ⟨by linarith,z,by linarith⟩
    have full : supp h = Finset.univ := by
      apply Finset.eq_univ_of_forall
      simp only [mem]
      rw [Fin.forall_fin_succ,Fin.forall_fin_two]
      change h 0 ≠ 0 ∧ h 1 ≠ 0 ∧ h 2 ≠ 0
      exact ⟨fun z => a (by linarith),a,fun z => a (by linarith)⟩
    rw [full,Finset.card_univ,Fintype.card_fin]
    decide
  · intro H
    have esc := (determined_iff_escapes B {0}).mp
      ((restricted_iff_determined B {0} p).mp (restricted_of_free B {0} H))
    let h : Fin 3 → ℝ := fun i => if i = 0 then -2 else 1
    have ker : B h = 0 := by
      apply Prod.ext
      · change (∑ i, h i) = 0
        simp [h,Fin.sum_univ_succ,Fin.sum_univ_two]
      · change h 1 - h 2 = 0
        simp [h]
    have ne : h ≠ 0 := fun e => by
      have c := congrFun e 1
      simp [h] at c
    obtain ⟨i,hi,lt⟩ := esc h ker ne
    simp [h,show i ≠ 0 by simpa using hi] at lt
    exact not_lt_of_ge zero_le_one lt
end Cross
