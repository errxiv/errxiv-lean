import Variation

/- Reverse transfer for fixed supports and strictly positive weights.
   The TV measurement now ALSO records the initial value. All equivalences
   below are proved by transporting signals, without either recovery theorem. -/
namespace ReverseTV
open Variation
variable {n : ℕ} {F : Type} [AddCommGroup F]
abbrev Coeff (n : ℕ) := Fin n → ℝ

noncomputable def unpack (w : Coeff n) : Signal n →+ Coeff n where
  toFun x i := diff x i / w i
  map_zero' := by ext i; simp [diff]
  map_add' x y := by
    ext i
    change (x i.succ + y i.succ - (x i.castSucc + y i.castSucc)) / w i = _
    rw [show x i.succ + y i.succ - (x i.castSucc + y i.castSucc) =
        (x i.succ - x i.castSucc) + (y i.succ - y i.castSucc) by linarith, add_div]
    rfl

def pack (w : Coeff n) (a : ℝ) (z : Coeff n) : Signal n :=
  decode (Fin.cases a (fun i => w i * z i))

variable (w : Coeff n) (hw : ∀ i, 0 < w i) (B : Coeff n →+ F) (S : Finset (Fin n))

@[simp] theorem initial (a : ℝ) (z : Coeff n) : pack w a z 0 = a := rfl

theorem gradient (a : ℝ) (z : Coeff n) (i : Fin n) :
    diff (pack w a z) i = w i * z i :=
  by
    change (pack w a z i.castSucc + w i * z i) - pack w a z i.castSucc = _
    exact add_sub_cancel_left _ _

include hw
@[simp] theorem unpack_pack (a : ℝ) (z : Coeff n) : unpack w (pack w a z) = z := by
  funext i
  change diff (pack w a z) i / w i = z i
  rw [gradient, mul_div_cancel_left₀ _ (hw i).ne']

theorem pack_unpack (x : Signal n) : pack w (x 0) (unpack w x) = x := by
  funext j
  induction j using Fin.induction with
  | zero => rfl
  | succ i ih =>
    change pack w (x 0) (unpack w x) i.castSucc + w i * (diff x i / w i) = x i.succ
    rw [ih, mul_div_cancel₀ _ (hw i).ne']
    simp [diff]

theorem same_initial {x y : Signal n} (ha : y 0 = x 0) (hne : y ≠ x) :
    unpack w y ≠ unpack w x := by
  intro h
  exact hne ((pack_unpack w hw y).symm.trans (by rw [ha,h,pack_unpack w hw]))

noncomputable def aug : Signal n →+ ℝ × F where
  toFun x := (x 0, B (unpack w x))
  map_zero' := by simp
  map_add' x y := by simp

def penalty (i : Fin n) (t : ℝ) := w i * |t|

theorem preserve (s : Finset (Fin n)) (x : Signal n) :
    Recovery.mass (penalty w) s (unpack w x) = ∑ i ∈ s, |diff x i| := by
  apply Finset.sum_congr rfl
  intro i _
  change w i * |diff x i / w i| = _
  rw [abs_div, abs_of_pos (hw i), mul_div_cancel₀ _ (hw i).ne']

theorem supports (x : Signal n) :
    (∀ i, i ∉ S → unpack w x i = 0) ↔ (∀ i, i ∉ S → diff x i = 0) := by
  simp [unpack, div_eq_zero_iff, (hw _).ne']

theorem objective :
    Recovery.Unique B (penalty w) S ↔ Exact (aug w B) S := by
  constructor
  · intro H x hx y hy hn
    have eq : (y 0, B (unpack w y)) = (x 0, B (unpack w x)) := hy
    have m := H _ ((supports w hw S x).mpr hx) (unpack w y)
      (congrArg Prod.snd eq) (same_initial w hw (congrArg Prod.fst eq) hn)
    rwa [preserve w hw, preserve w hw] at m
  · intro H x hx y hy hn
    have hs := (supports w hw S (pack w 0 x)).mp (by rw [unpack_pack w hw]; exact hx)
    have he : aug w B (pack w 0 y) = aug w B (pack w 0 x) := by
      simp [aug, unpack_pack w hw, hy]
    have ne : pack w 0 y ≠ pack w 0 x := by
      intro h
      exact hn (by simpa only [unpack_pack w hw] using congrArg (unpack w) h)
    have m := H _ hs _ he ne
    rwa [← preserve w hw, ← preserve w hw, unpack_pack w hw, unpack_pack w hw] at m

theorem kernel :
    Recovery.NSP B (penalty w) S ↔ Gap (aug w B) S := by
  constructor
  · intro H h ha hn
    have eq : (h 0, B (unpack w h)) = ((0:ℝ),(0:F)) := ha
    have ne := same_initial w hw (x := 0) (y := h) (congrArg Prod.fst eq) hn
    rw [map_zero] at ne
    have m := H (unpack w h) (congrArg Prod.snd eq) ne
    rwa [preserve w hw, preserve w hw] at m
  · intro H h ha hn
    have he : aug w B (pack w 0 h) = 0 := by simp [aug, unpack_pack w hw, ha]
    have ne : pack w 0 h ≠ 0 := by
      intro e
      exact hn (by simpa only [unpack_pack w hw, map_zero] using congrArg (unpack w) e)
    have m := H _ he ne
    rwa [← preserve w hw, ← preserve w hw, unpack_pack w hw] at m

theorem fromTV (tv : Exact (aug w B) S ↔ Gap (aug w B) S) :
    Recovery.Unique B (penalty w) S ↔ Recovery.NSP B (penalty w) S :=
  (objective w hw B S).trans (tv.trans (kernel w hw B S).symm)

-- This is a conditional transport in each direction, for the same S.
-- No theorem about uniform recovery over all supports is invoked here.
theorem matched :
    (Recovery.Unique B (penalty w) S ↔ Recovery.NSP B (penalty w) S) ↔
    (Exact (aug w B) S ↔ Gap (aug w B) S) := by
  constructor
  · intro base
    exact (objective w hw B S).symm.trans (base.trans (kernel w hw B S))
  · exact fromTV w hw B S

#print axioms fromTV
#print axioms matched
end ReverseTV
