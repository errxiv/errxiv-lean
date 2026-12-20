import Lean

-- PaperTables.lean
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

syntax (name := measuredFact) "measured_fact " ident ppSpace term:lead " := " term " verifies " term : command

@[command_elab measuredFact]
def elabMeasuredFact : CommandElab := fun stx => do
  match stx with
  | `(command| measured_fact $name:ident $pattern:term := $data:term verifies $prop:term) =>
    let measurements := mkIdent (name.getId.getPrefix ++ `measurements)
    elabCommand (← `(def $measurements:ident := $data))
    elabCommand (← `(theorem $name:ident :
      let $pattern:term := $measurements; $prop := by decide))
  | _ => throwUnsupportedSyntax

macro "paper_enum " name:ident " := " xs:ident,+ : command => do
  let cs := xs.getElems
  let arms ← cs.mapM fun c => `(Lean.Parser.Command.ctor| | $c:ident)
  `(command| inductive $name:ident where
      $arms:ctor*
    deriving DecidableEq)

-- Two observed integer differences, with independently supplied expected values.
macro "paired_gaps " name:ident
    "(" a₁:term "," b₁:term "," d₁:term ")"
    "(" a₂:term "," b₂:term "," d₂:term ")" : command =>
  `(command| table_fact $name :
      (($a₁ : Int) - $b₁ = $d₁) ∧ (($a₂ : Int) - $b₂ = $d₂))
