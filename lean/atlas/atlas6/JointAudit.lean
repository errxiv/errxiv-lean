import JointBoundary
open Lean Elab Command CompleteEight
run_cmd do
  for name in [`CompleteEight.inside,`CompleteEight.lift,`CompleteEight.bridge,`CompleteEight.Long.members,`CompleteEight.Long.small,`CompleteEight.Long.injective,`CompleteEight.Long.lost,`CompleteEight.Long.approx,`CompleteEight.Tie.members,`CompleteEight.Tie.small,`CompleteEight.Tie.injective,`CompleteEight.Tie.tied,`CompleteEight.Tie.least,`CompleteEight.Tie.approx,`CompleteEight.Short.members,`CompleteEight.Short.small,`CompleteEight.Short.zero,`CompleteEight.Short.inj,`CompleteEight.Short.allweak,`CompleteEight.Short.fails,`CompleteEight.Short.lost,`CompleteEight.Short.gram,`CompleteEight.sound,`CompleteEight.emptySize,`CompleteEight.emptyGram,`CompleteEight.emptyStrict,`CompleteEight.easy,`CompleteEight.equalCols,`CompleteEight.collide,`CompleteEight.vanish,`CompleteEight.complete,`CompleteEight.legal,`CompleteEight.more,`CompleteEight.least,`CompleteEight.algorithm,`CompleteEight.example1,`CompleteEight.example2,`CompleteEight.example3,`CompleteEight.example4,`CompleteEight.example5,`CompleteEight.example6,`CompleteEight.example7,`CompleteEight.example8,`CompleteEight.example9,`CompleteEight.count,`CompleteEight.force,`CompleteEight.lawOf,`CompleteEight.required,`CompleteEight.lowerBound,`CompleteEight.nineCover,`CompleteEight.onlyNine,`CompleteEight.Boundary.fit,`CompleteEight.Boundary.sharp,`CompleteEight.Boundary.failure] do
    let some (.thmInfo _) := (← getEnv).find? name | throwError "not a theorem {name}"
    let ax ← collectAxioms name
    unless ax.all (fun a => [`propext,`Classical.choice,`Quot.sound].contains a) do
      throwError "unexpected axioms {name} {ax}"
    IO.println s!"VALID {name}"

#eval show IO Unit from do
  for n in List.range 256 do
    let p := input n
    IO.println ("ROW " ++ printBits p ++ " " ++ printBits (close p))
