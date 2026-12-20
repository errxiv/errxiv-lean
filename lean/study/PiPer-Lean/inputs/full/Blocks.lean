import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Card

/- W2126444227 p2 Prop.1 and W2136863976 p2 Prop.1.
   Generalize round1/Sparse to heterogeneous blocks, including singletons. -/
namespace Blocks
variable {I F : Type} {E : I → Type} [∀ i, AddCommGroup (E i)] [∀ i, DecidableEq (E i)] [Fintype I] [DecidableEq I] [AddCommGroup F]

noncomputable def supp (x : (i : I) → E i) := Finset.univ.filter (fun i => x i ≠ 0)
omit [DecidableEq I] in
theorem mem (x : (i : I) → E i) (i : I) : i ∈ supp x ↔ x i ≠ 0 := by simp [supp]

theorem split (h : (i : I) → E i) (k : ℕ) (small : (supp h).card ≤ 2*k) :
    ∃ x y, (supp x).card ≤ k ∧ (supp y).card ≤ k ∧ x - y = h := by
  obtain ⟨S,sub,size⟩ := Finset.exists_subset_card_eq (min_le_right k (supp h).card)
  let x : (i : I) → E i := fun i => if i ∈ S then h i else 0
  let y : (i : I) → E i := fun i => if i ∈ S then 0 else -h i
  have sx : supp x ⊆ S := by
    intro i hi
    by_contra hn
    exact (mem x i).mp hi (if_neg hn)
  have sy : supp y ⊆ supp h \ S := by
    intro i hi
    have ne := (mem y i).mp hi
    refine Finset.mem_sdiff.mpr ⟨(mem h i).mpr ?_,fun hs => ne (if_pos hs)⟩
    intro z
    exact ne (by simp [y,z])
  have sz := Finset.card_sdiff_add_card_eq_card sub
  refine ⟨x,y,(Finset.card_le_card sx).trans ?_,(Finset.card_le_card sy).trans ?_,?_⟩
  · rw [size]; exact min_le_left _ _
  · omega
  · funext i; by_cases hi : i ∈ S <;> simp [x,y,hi]

variable (A : ((i : I) → E i) →+ F) (k : ℕ)
def identifies := ∀ x y, (supp x).card ≤ k → (supp y).card ≤ k → A x = A y → x = y
def threshold := ∀ h, A h = 0 → h ≠ 0 → 2*k < (supp h).card

theorem spark : identifies A k ↔ threshold A k := by
  constructor
  · intro H h ha hn
    by_contra bad
    obtain ⟨x,y,hx,hy,e⟩ := split h k (le_of_not_gt bad)
    rw [← e,map_sub] at ha
    exact hn (e.symm.trans (sub_eq_zero.mpr (H x y hx hy (sub_eq_zero.mp ha))))
  · intro H x y hx hy he
    by_contra ne
    have lt := H (x-y) (by rw [map_sub,he,sub_self]) (sub_ne_zero.mpr ne)
    have sub : supp (x-y) ⊆ supp x ∪ supp y := by
      intro i hi
      by_contra bad
      simp only [Finset.mem_union,mem,not_or,not_not] at bad
      exact (mem _ i).mp hi (by simp [bad.1,bad.2])
    have bd := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    omega

-- Existence only. No complexity bound on this decoder.
omit [DecidableEq I] in
theorem decoder : (∃ D : F → ((i : I) → E i), ∀ x, (supp x).card ≤ k → D (A x) = x) ↔
    identifies A k := by
  constructor
  · rintro ⟨D,hd⟩ x y hx hy ha
    exact (hd x hx).symm.trans (by rw [ha,hd y hy])
  · intro H
    classical
    let P := fun b x => (supp x).card ≤ k ∧ A x = b
    refine ⟨fun b => if h : ∃ x, P b x then Classical.choose h else 0, ?_⟩
    intro x hx
    have ex : ∃ y, P (A x) y := ⟨x,hx,rfl⟩
    simp only [dif_pos ex]
    exact H _ _ (Classical.choose_spec ex).1 hx (Classical.choose_spec ex).2
end Blocks
