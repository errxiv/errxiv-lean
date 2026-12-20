import Lean

open Lean Elab Command

/-! Shared closed-table schema. No external files, axioms, unsafe, native_decide.

    observations Nat a = 12, b = 3   -- def a : Nat := 12, def b : Nat := 3
    observations Int d = -7          -- the type argument is any type ident
    table_fact name : p              -- theorem name : p := by decide

Long names stay long: no alias rewriting, so kernel types are the written ones.
Use plain `--` comments if doc comments are dropped by the elaborator. -/

syntax obsEntry := ident " = " term
syntax "observations " ident obsEntry,+ : command

elab_rules : command
  | `(command| observations $ty:ident $entries:obsEntry,*) => do
      for e in entries.getElems do
        let x : TSyntax `ident := ⟨e.raw[0]⟩
        let v : Term := ⟨e.raw[2]⟩
        elabCommand (← `(command| def $x : $ty := $v))

macro "table_fact " name:ident " : " p:term : command =>
  `(command| theorem $name : $p := by decide)
