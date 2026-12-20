import Lean

open Lean

def standardAxiom (n : Name) : Bool :=
  n == `propext || n == `Quot.sound || n == `Classical.choice

def kindTag : ConstantInfo → String
  | .thmInfo _ => "THEOREM"
  | .defnInfo _ => "DEF"
  | .inductInfo _ => "TYPE"
  | .ctorInfo _ => "CTOR"
  | .recInfo _ => "REC"
  | .axiomInfo _ => "AXIOM"
  | .opaqueInfo _ => "OPAQUE"
  | .quotInfo _ => "QUOT"

partial def collectAxiomsIn (env : Environment) (decl : Name) : NameSet :=
  let rec go (visited : NameSet) (axioms : NameSet) : List Name → NameSet
    | [] => axioms
    | n :: rest =>
      if visited.contains n then go visited axioms rest
      else
        let visited := visited.insert n
        match env.find? n with
        | some (.axiomInfo _) => go visited (axioms.insert n) rest
        | some ci =>
          let refs := ci.type.getUsedConstants.toList ++ (ci.value?.map (·.getUsedConstants.toList)).getD []
          go visited axioms (refs ++ rest)
        | none => go visited axioms rest
  go {} {} [decl]

def main (args : List String) : IO Unit := do
  match args with
  | [origDir, newDir, declFile, baseLeanPath] =>
    let basePaths := baseLeanPath.splitOn ":" |>.map System.FilePath.mk
    let sysroot ← findSysroot
    let sysLibs := [sysroot / "lib" / "lean"]
    searchPathRef.set (System.FilePath.mk origDir :: basePaths ++ sysLibs)
    let envOrig ← importModules #[{ module := `PaperCollection }] {} 0 (loadExts := false)
    searchPathRef.set (System.FilePath.mk newDir :: basePaths ++ sysLibs)
    let envNew ← importModules #[{ module := `PaperCore }, { module := `Hydragen }] {} 0 (loadExts := false)
    let lines := (← IO.FS.readFile declFile).splitOn "\n" |>.filter (·.trim != "")
    let allDecls := lines ++ ["THEOREM Hydragen.hydragen_prefixSuffix"]
    let mut checked := 0
    let mut failures := 0
    for line in allDecls do
      let parts := line.trim.splitOn " "
      let expectedKind := parts[0]!
      let nameStr := parts[1]!
      let name := nameStr.splitOn "." |>.foldl Name.mkStr Name.anonymous
      match envOrig.find? name, envNew.find? name with
      | none, _ =>
        IO.println s!"FAIL missing in orig: {name}"
        failures := failures + 1
      | _, none =>
        IO.println s!"FAIL missing in new: {name}"
        failures := failures + 1
      | some ciOrig, some ciNew =>
        if kindTag ciOrig != kindTag ciNew || kindTag ciNew != expectedKind then
          IO.println s!"FAIL kind mismatch {name}: expected={expectedKind} orig={kindTag ciOrig} new={kindTag ciNew}"
          failures := failures + 1
        else if ciOrig.levelParams.length != ciNew.levelParams.length then
          IO.println s!"FAIL levelParams {name}: orig={ciOrig.levelParams.length} new={ciNew.levelParams.length}"
          failures := failures + 1
        else
          -- Align level parameter names if needed
          let tOrig := ciOrig.type.instantiateLevelParams ciOrig.levelParams (ciNew.levelParams.map Level.param)
          let ok := match Kernel.isDefEq envNew {} tOrig ciNew.type with
            | .ok true => true
            | _ => false
          if !ok then
            IO.println s!"FAIL type mismatch {name}"
            failures := failures + 1
          else
            let axs := collectAxiomsIn envNew name
            let bad := axs.toList.filter (!standardAxiom ·)
            if !bad.isEmpty then
              IO.println s!"FAIL forbidden axioms {name}: {bad}"
              failures := failures + 1
            else
              checked := checked + 1
    -- Check Hydragen directly references Attention.mass_pos
    match envNew.find? `Hydragen.hydragen_prefixSuffix with
    | some ci =>
      let refs := (ci.value?.map (·.getUsedConstants)).getD #[]
      if !refs.contains `Attention.mass_pos then
        IO.println "FAIL Hydragen missing direct proof link Attention.mass_pos"
        failures := failures + 1
    | none =>
      IO.println "FAIL Hydragen missing"
      failures := failures + 1
    IO.println s!"KERNEL CHECK COMPLETE: {checked}/{allDecls.length} passed, {failures} failures"
    if failures > 0 then IO.Process.exit 1
  | _ =>
    IO.println "usage: CheckAll369 <origDir> <newDir> <declFile> <baseLeanPath>"
    IO.Process.exit 1
