import Hilbert
open Lean Elab Command Meta
open RealSpace
run_cmd do
  let eqs := [`RealSpace.reflect,`RealSpace.energy,`RealSpace.mono,`RealSpace.complement,
    `RealSpace.half,`RealSpace.maximal,`RealSpace.resolvent,`RealSpace.adjoint]
  let imps := [`RealSpace.lip,`RealSpace.preserve,`RealSpace.testIdentity,`RealSpace.gramBound,
    `RealSpace.recover,`RealSpace.keepLip,`RealSpace.testLip]
  for name in eqs ++ imps ++ [`RealSpace.failure,`RealSpace.compose] do
    let some (.thmInfo info) := (← getEnv).find? name | throwError "missing {name}"
    let axs ← collectAxioms name
    unless axs.all (fun a => [`propext,`Quot.sound,`Classical.choice].contains a) do
      throwError "unapproved axioms {name}"
    IO.println s!"CHECK {name}"
    if name == `RealSpace.failure then continue
    liftTermElabM do
      let arity := if eqs.contains name then 0 else if imps.contains name then 1 else 2
      forallBoundedTelescope info.type (some (info.type.getForallArity - arity)) fun xs b => do
        let (l,r) ← if arity == 0 then do
            unless b.isAppOfArity ``Iff 2 do throwError "expected iff"
            pure (b.getAppArgs[0]!,b.getAppArgs[1]!)
          else do
            unless b.isArrow do throwError "expected implication"
            pure (b.bindingDomain!,b.bindingBody!)
        let some a := l.getAppFn.constName? | throwError "bad source"
        if arity == 2 then
          unless r.isArrow && r.bindingDomain!.isAppOf ``Firm && r.bindingBody!.isAppOf ``Composite
            && a == ``Preserve && l.getAppArgs.back! == xs[xs.size-2]!
            && r.bindingDomain!.getAppArgs.back! == xs.back! &&
            r.bindingBody!.getAppArgs.toList.reverse.take 2 == xs.toList.reverse.take 2 do
              throwError "bad composition"
          IO.println s!"OP {name} 2 Preserve+Firm Composite"
        else
          let some c := r.getAppFn.constName? | throwError "bad destination"
          unless l.getAppArgs.back! == xs.back! && r.getAppArgs.back! == xs.back! do
            throwError "different parameters"
          IO.println s!"OP {name} {arity} {a} {c}"
