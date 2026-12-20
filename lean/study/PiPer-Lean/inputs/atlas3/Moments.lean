import Sparse
import Mathlib.Tactic.Ring
namespace Moments
noncomputable section
variable {I : Type} [DecidableEq I] (a : I → ℝ)
-- A direct elimination: kill one node and reduce the number of moments by one.
theorem cancel (ha : Function.Injective a) (s : Finset I) (h : I → ℝ)
    (v : ∀ j : ℕ, j < s.card → ∑ i ∈ s, h i * (a i)^j = 0) :
    ∀ i ∈ s, h i = 0 := by
  induction s using Finset.induction_on generalizing h with
  | empty => simp
  | @insert u s hu ih =>
    rw [Finset.card_insert_of_not_mem hu] at v
    let z := fun i => h i * (a i-a u)
    have r : ∀ j : ℕ, j < s.card → ∑ i ∈ s, z i * (a i)^j = 0 := by
      intro j hj
      have sub : ∑ i ∈ insert u s, z i * (a i)^j =
          (∑ i ∈ insert u s, h i * (a i)^(j+1)) -
          (∑ i ∈ insert u s, h i * (a i)^j) * a u := by
        rw [Finset.sum_mul,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        unfold z
        rw [pow_succ]
        ring
      rw [v _ (by omega),v _ (by omega),Finset.sum_insert hu] at sub
      simpa [z] using sub
    have w (i : I) (hi : i ∈ s) : h i = 0 := by
      have ne : a i ≠ a u := fun eq => hu ((ha eq) ▸ hi)
      exact (mul_eq_zero.mp (ih z r i hi)).resolve_right (sub_ne_zero.mpr ne)
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|p
    · have y := v 0 (by omega)
      rw [Finset.sum_insert hu,Finset.sum_eq_zero (fun j hj => by rw [w j hj,zero_mul])] at y
      simpa using y
    · exact w i p

variable [Fintype I] (m k : ℕ)
def read : (I → ℝ) →+ (Fin m → ℝ) where
  toFun x j := ∑ i, x i * a i ^ (j:ℕ)
  map_zero' := by ext; simp
  map_add' := by intros;ext;simp [add_mul,Finset.sum_add_distrib]
def full := ∀ h, read a m h = 0 → (Sparse.supp h).card ≤ m → h = 0
def distinct := Function.Injective a
def single := Function.Injective (fun i => fun j : Fin m => a i ^ (j:ℕ))
def unique := Sparse.identifies (read a m) k
def decode := ∃ D : (Fin m → ℝ) → (I → ℝ), ∀ x, (Sparse.supp x).card ≤ k → D (read a m x) = x

omit [DecidableEq I] in
theorem rankRule : distinct a → full a m := by
  classical
  intro d h z sm
  let s := Sparse.supp h
  have w : ∀ j : ℕ, j < s.card → ∑ i ∈ s, h i * (a i)^j = 0 := by
    intro j hj
    have v := congrFun z ⟨j,lt_of_lt_of_le hj sm⟩
    change ∑ i, h i * (a i)^j = (0:ℝ) at v
    rw [← v]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ ne
    have b := mt (Sparse.mem h i).mpr ne
    rw [not_ne_iff.mp b,zero_mul]
  funext i
  by_cases p : i ∈ s
  · exact cancel a d s h w i p
  · exact not_ne_iff.mp (mt (Sparse.mem h i).mpr p)

theorem recoverRule (size : 2*k ≤ m) : full a m → unique a m k := by
  intro d
  apply (Sparse.spark _ _).mpr
  intro h e ne
  exact lt_of_not_ge (fun b => ne (d h e (le_trans b size)))

omit [DecidableEq I] in
theorem columnRule (positive : 0 < k) : unique a m k → single a m := by
  classical
  intro d i j q
  let unit := fun u : I => fun l : I => if l=u then (1:ℝ) else 0
  have count (u : I) : (Sparse.supp (unit u)).card ≤ k := by
    have sub : Sparse.supp (unit u) ⊆ {u} := by
      intro t h
      have ne := (Sparse.mem _ _).mp h
      by_contra b
      simp [unit,Finset.mem_singleton.mpr.mt b] at ne
    exact (Finset.card_le_card sub).trans (by simpa using positive)
  have e : read a m (unit i) = read a m (unit j) := by
    ext b
    simpa [read,unit] using congrFun q b
  have id := congrFun (d _ _ (count i) (count j) e) i
  by_cases ne : i = j
  · exact ne
  simp [unit,ne] at id

omit [DecidableEq I] [Fintype I] in
theorem distinctRule : single a m → distinct a := by
  intro d i j h
  apply d
  simp [h]
omit [DecidableEq I] in
theorem decoderRule : decode a m k ↔ unique a m k := Sparse.decoder _ _
end
end Moments
