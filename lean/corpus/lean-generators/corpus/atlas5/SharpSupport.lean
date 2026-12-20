import Blocks
import CircleGrid
open Finset Blocks
namespace SharpSupport
noncomputable section
variable {I : Type} [Fintype I]
variable (A : (I → ℂ) →+ (I → ℂ))
def uncertainty := ∀ h, h ≠ 0 → Fintype.card I < (supp h).card + (supp (A h)).card
def sample := ∀ S : Finset I, ∀ h, (supp h).card ≤ S.card →
    (∀ i ∈ S, A h i = 0) → h = 0
def separate := ∀ S : Finset I, ∀ x y, (supp x).card + (supp y).card ≤ S.card →
    (∀ i ∈ S, A x i = A y i) → x = y
theorem zero : ¬ (∀ h, Fintype.card I < (supp h).card + (supp (A h)).card) := by
  intro bad
  simpa [supp] using bad 0

theorem erase : uncertainty A → sample A := by
  intro u S h low v
  by_contra e
  have b := u h e
  classical
  have sub : supp (A h) ⊆ univ \ S := by
    intro i hi
    exact mem_sdiff.mpr ⟨mem_univ _,fun hs => (Blocks.mem _ _).mp hi (v i hs)⟩
  have q := card_le_card sub
  have eq := card_sdiff_add_card_eq_card (subset_univ S)
  rw [card_univ] at eq
  omega
theorem reverse : sample A → uncertainty A := by
  classical
  intro a h ne
  let S := univ \ supp (A h)
  have eq : S.card + (supp (A h)).card = Fintype.card I :=
    (card_sdiff_add_card_eq_card (subset_univ _)).trans card_univ
  by_contra! q
  exact ne (a S h (by omega) (fun i hi => by
    have n := (mem_sdiff.mp hi).2
    simpa [Blocks.mem] using n))
theorem diff : sample A → separate A := by
  classical
  intro a S x y c v
  have sub : supp (x-y) ⊆ supp x ∪ supp y := by
    intro i hi
    by_contra bad
    simp only [mem_union,Blocks.mem,not_or,not_not] at bad
    exact (Blocks.mem _ _).mp hi (by simp [bad.1,bad.2])
  exact sub_eq_zero.mp (a S (x-y) ((card_le_card sub).trans ((card_union_le _ _).trans c))
    (fun i hi => by simp [map_sub,v i hi]))
theorem restrict : separate A → sample A := by
  intro a S x c v
  exact a S x 0 (by simpa [supp] using c) (fun i hi => by simp [v i hi])
theorem common (a : uncertainty A) (S : Finset I) (x y : I → ℂ)
    (u : 2*(supp x).card ≤ S.card) (v : 2*(supp y).card ≤ S.card)
    (e : ∀ i ∈ S, A x i = A y i) : x = y :=
  diff A (erase A a) S x y (by omega) e
end
end SharpSupport
