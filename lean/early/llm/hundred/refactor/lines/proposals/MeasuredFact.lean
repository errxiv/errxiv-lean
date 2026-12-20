import Lean

open Lean Elab Command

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
