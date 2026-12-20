/- Source: Gopher (P078), PDF p.6, Table 1 "Model architecture details" and its caption
   ("The feed-forward size is always 4 x d_model").  Rows: 44M, 117M, 417M, 1.4B, 7.1B,
   Gopher 280B.  Scope: the row-wise invariant heads x key/value size = d_model, checked
   as a Boolean scan over the actual six rows, and the 280B feed-forward width.
   Pure Nat/Bool, so no imports are needed. -/

namespace Gopher

/-- One row of Gopher Table 1. -/
structure ArchRow where
  layers : Nat
  heads : Nat
  kvSize : Nat
  dModel : Nat
  deriving DecidableEq

/-- Feed-forward width as fixed by the caption: 4 x d_model. -/
def ArchRow.ffnWidth (r : ArchRow) : Nat :=
  4 * r.dModel

/-- Boolean test of the Table 1 relation for one row. -/
def ArchRow.headsKvMatchesDModel (r : ArchRow) : Bool :=
  r.heads * r.kvSize == r.dModel

/-- All six rows of Table 1, in printed order. -/
def table1 : List ArchRow :=
  [⟨8, 16, 32, 512⟩,
   ⟨12, 12, 64, 768⟩,
   ⟨12, 12, 128, 1536⟩,
   ⟨24, 16, 128, 2048⟩,
   ⟨32, 32, 128, 4096⟩,
   ⟨80, 128, 128, 16384⟩]

/-- Gopher 280B row, used for the feed-forward width. -/
def gopher280B : ArchRow := ⟨80, 128, 128, 16384⟩

/-- Every Table 1 row passes heads x key/value size = d_model, and the 280B row has
    feed-forward width 4 x 16384 = 65536. -/
theorem table1_invariant_and_gopher_ffn :
    table1.all ArchRow.headsKvMatchesDModel = true ∧ gopher280B.ffnWidth = 65536 := by
  refine ⟨?_, ?_⟩
  · rfl
  · rfl

end Gopher
