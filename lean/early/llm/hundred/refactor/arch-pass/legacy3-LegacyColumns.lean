import Lean

open Lean Elab Command

/-! Compatibility-layer table restorer (counted as compatibility cost).

    legacy_table ErnieCorpus [webCorpusInHundredMillionTokens,
      searchCorpusInHundredMillionTokens]

For a right-nested product `ErnieCorpus.measurements := (x1, x2, x3)` this emits
fully qualified public definitions, without any `namespace` command:

    def ErnieCorpus.webCorpusInHundredMillionTokens :=
      Prod.fst ErnieCorpus.measurements
    def ErnieCorpus.searchCorpusInHundredMillionTokens :=
      Prod.fst (Prod.snd ErnieCorpus.measurements)
    def ErnieCorpus.webAndSearchCorpusTotal :=
      Prod.snd (Prod.snd ErnieCorpus.measurements)

Types are inferred (Nat / Int / nested List all work). Projections are built by
repeated explicit `Prod.fst` / `Prod.snd` application: no `.1` spelling, no extra
projection on the last column, no data decoding, no file access, no axioms.
Use `--` comments if doc comments are dropped by the elaborator. -/

syntax "legacy_table " ident "[" ident,* "]" : command

elab_rules : command
  | `(command| legacy_table $ns:ident [$names:ident,*]) => do
      let xs := names.getElems
      let n := xs.size
      let src : Term := ⟨mkIdent (ns.getId ++ `measurements)⟩
      for i in [0:n] do
        let col : TSyntax `ident := mkIdent (ns.getId ++ xs[i]!.getId)
        let mut t : Term := src
        for _ in [0:i] do
          t ← `(term| Prod.snd $t)
        if i + 1 < n then
          t ← `(term| Prod.fst $t)
        elabCommand (← `(command| def $col := $t))

-- Expand a row-major grid of legacy projection names.
syntax "legacy_grid " ident "[" ident,* "]" "[" ident,* "]" : command

macro_rules
  | `(command| legacy_grid $ns:ident [$rows:ident,*] [$cols:ident,*]) => do
      let mut names : Array (TSyntax `ident) := #[]
      for r in rows.getElems do
        for c in cols.getElems do
          names := names.push (mkIdent (Name.mkSimple (r.getId.toString ++ c.getId.toString)))
      `(command| legacy_table $ns [$names,*])
