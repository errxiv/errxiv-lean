import Lean

open Lean Elab Command

/-! Shared data/assertion layer for paper tables.

    numeric_table theoremId : Nat [longName as short = 3, other as o = 4]
      verifies short + o = 7

One elaborator emits, in order:
  * `def longName : Nat := 3` for every entry (original public name, written once);
  * `theorem theoremId : ((fun (short : Nat) => ((fun (o : Nat) => short + o = 7)
       other)) longName) := by decide`.
Binders are nested one at a time in reverse entry order, each applied to its
long name. Beta reduction makes the statement definitionally the original
formula, so the kernel checks the same closed proposition with ordinary
`decide`. `Nat`, `Int`, or any other type ident can be passed. Binders are the
user-written short idents, so they resolve in the body: no notation, no AST
rewriting, no multi-binder splice. No external files, axioms, unsafe code, or
native decidability. Use `--` comments if doc comments are dropped. -/

syntax caseEntry := ident " as " ident " = " term
syntax "numeric_table " ident " : " ident "[" caseEntry,* "]" " verifies " term : command

elab_rules : command
  | `(command| numeric_table $thm:ident : $ty:ident [$entries:caseEntry,*] verifies $p:term) => do
      let mut pairs : Array (TSyntax `ident × TSyntax `ident) := #[]
      for e in entries.getElems do
        let long : TSyntax `ident := ⟨e.raw[0]⟩
        let short : TSyntax `ident := ⟨e.raw[2]⟩
        let val : Term := ⟨e.raw[4]⟩
        elabCommand (← `(command| def $long : $ty := $val))
        pairs := pairs.push (long, short)
      let mut body : Term := p
      for (long, short) in pairs.reverse do
        body ← `(term| ((fun ($short : $ty) => $body) $long))
      elabCommand (← `(command| theorem $thm : $body := by decide))
