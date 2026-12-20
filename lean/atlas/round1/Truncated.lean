import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Card

/- W2075506710 (8)-(9) and W2150224753 (13).
   We fix the penalized set T, and S ⊆ T. Coordinates outside T are free.
   Our pointwise calculation never divides by a potentially zero tail. -/
namespace Truncated
variable {I F : Type} [DecidableEq I] [AddCommGroup F]
variable (T S : Finset I)

def mass (U : Finset I) (x : I → ℝ) := ∑ i ∈ U, |x i|
def fits (x : I → ℝ) := ∀ i ∈ T \ S, x i = 0
def delta (h : I → ℝ) := mass (T \ S) h - mass S h

theorem lower (sub : S ⊆ T) (x h : I → ℝ) (hx : fits T S x) :
    delta T S h ≤ mass T (x+h) - mass T x := by
  have split : ∀ z : I → ℝ, mass (T \ S) z + mass S z = mass T z :=
    fun _ => Finset.sum_sdiff sub
  have eq : mass (T \ S) (x+h) = mass (T \ S) h := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [hx i hi]
  have zero : mass (T \ S) x = 0 := Finset.sum_eq_zero fun i hi => by simp [hx i hi]
  have tri : mass S x ≤ mass S (x+h) + mass S h := by
    unfold mass
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by simpa using abs_sub (x i + h i) (h i)
  unfold delta
  linarith [split x, split (x+h)]

theorem attained (sub : S ⊆ T) (h : I → ℝ) :
    ∃ x, fits T S x ∧ mass T (x+h) - mass T x = delta T S h := by
  let x := fun i => if i ∈ S then -h i else 0
  have hx : fits T S x := fun i hi => if_neg (Finset.mem_sdiff.mp hi).2
  refine ⟨x,hx,?_⟩
  have e : mass T x = mass S h := by
    calc
      _ = mass S x := (Finset.sum_subset sub fun i _ hi => by simp [x,hi]).symm
      _ = _ := Finset.sum_congr rfl fun i hi => by simp [x,hi]
  have f : mass T (x+h) = mass (T \ S) h := by
    calc
      _ = mass (T \ S) (x+h) := by
        symm
        apply Finset.sum_subset Finset.sdiff_subset
        intro i hi hn
        have hs : i ∈ S := by
          by_contra bad
          exact hn (Finset.mem_sdiff.mpr ⟨hi,bad⟩)
        simp [x,hs]
      _ = _ := Finset.sum_congr rfl fun i hi => by simp [hx i hi]
  rw [e,f]; rfl

variable (A : (I → ℝ) →+ F)
theorem exact (sub : S ⊆ T) :
    (∀ x, fits T S x → ∀ y, A y = A x → y ≠ x → mass T x < mass T y) ↔
    (∀ h, A h = 0 → h ≠ 0 → mass S h < mass (T \ S) h) := by
  constructor
  · intro H h ha hn
    obtain ⟨x,hx,eq⟩ := attained T S sub h
    have lt := H x hx (x+h) (by rw [map_add,ha,add_zero])
      (fun e => hn (add_left_cancel (e.trans (add_zero x).symm)))
    unfold delta at eq
    linarith
  · intro H x hx y ha hn
    have lt := H (y-x) (by rw [map_sub,ha,sub_self]) (sub_ne_zero.mpr hn)
    have bd := lower T S sub x (y-x) hx
    rw [add_comm x,sub_add_cancel] at bd
    unfold delta at bd
    linarith

-- Any proposed lower bound on the objective increase is testable on the kernel.
theorem margin (sub : S ⊆ T) (b : (I → ℝ) → ℝ) :
    (∀ x, fits T S x → ∀ y, A y = A x → b (y-x) ≤ mass T y - mass T x) ↔
    (∀ h, A h = 0 → b h ≤ delta T S h) := by
  constructor
  · intro H h ha
    obtain ⟨x,hx,eq⟩ := attained T S sub h
    have bd := H x hx (x+h) (by rw [map_add,ha,add_zero])
    rwa [add_comm x h,add_sub_cancel_right,add_comm h x,eq] at bd
  · intro H x hx y ha
    have bd := lower T S sub x (y-x) hx
    rw [add_comm x,sub_add_cancel] at bd
    exact (H _ (by rw [map_sub,ha,sub_self])).trans bd
end Truncated
