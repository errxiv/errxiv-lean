import PaperTables

/- Shared architecture row and parameterized width/head laws. Gopher, AlexaTM,
   and Baichuan-2 retain their original public names in their own modules. -/
namespace ArchRows

structure Row where
  layers : Nat
  heads : Nat
  kvSize : Nat
  dModel : Nat
  deriving DecidableEq

def Row.ffnWidth (r : Row) : Nat := 4 * r.dModel

def Row.headsKvMatchesDModel (r : Row) : Bool :=
  r.heads * r.kvSize == r.dModel

theorem headWidth (layers heads width : Nat) (h : heads ≠ 0)
    (hw : width = heads * 128) :
    width / heads = 128 := by
  subst width
  exact Nat.mul_div_cancel_left 128 (Nat.pos_of_ne_zero h)

theorem ffnWidth_eq (width : Nat) : (Row.mk 0 0 0 width).ffnWidth = 4 * width := rfl

end ArchRows
