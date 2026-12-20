import PaperTables

-- Gopher (Rae et al. 2021), Table 1: architecture configurations.
-- The 4x FFN width rule is a Gopher/Alexa configuration fact, not a universal law.
namespace Gopher

structure ArchRow where
  layers : Nat
  heads : Nat
  kvSize : Nat
  dModel : Nat
  deriving DecidableEq

def ArchRow.ffnWidth (r : ArchRow) : Nat := 4 * r.dModel

def ArchRow.headsKvMatchesDModel (r : ArchRow) : Bool :=
  r.heads * r.kvSize == r.dModel

def table1 : List ArchRow :=
  [⟨8, 16, 32, 512⟩, ⟨12, 12, 64, 768⟩, ⟨12, 12, 128, 1536⟩,
   ⟨24, 16, 128, 2048⟩, ⟨32, 32, 128, 4096⟩, ⟨80, 128, 128, 16384⟩]

def gopher280B : ArchRow := ⟨80, 128, 128, 16384⟩

theorem table1_invariant_and_gopher_ffn :
    table1.all ArchRow.headsKvMatchesDModel = true ∧ gopher280B.ffnWidth = 65536 := by
  refine ⟨?_, ?_⟩ <;> rfl

end Gopher
