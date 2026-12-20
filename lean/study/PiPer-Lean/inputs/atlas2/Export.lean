import Extend
open Lean Elab Command Meta

run_cmd do
  let iffRules := [`Atlas.pair,`Atlas.pairSide,`Atlas.both,`Atlas.spec,`Atlas.stability,
    `Atlas.recovery,`Atlas.mass,`Atlas.tv,`Atlas.gap,`Atlas.trunc,`Atlas.posCost,`Atlas.posUnique,
    `Atlas.count,`Atlas.outside,`Atlas.signed,`Atlas.kernel,`Atlas.decode,`Atlas.scalarBlock,
    `Atlas.bKernel,`Atlas.bDecode,`Atlas.sparseMin,`Atlas.fibre,`Atlas.collide,`Atlas.lowerEquiv,`Atlas.perturb,`Atlas.descent,`Atlas.independent,`Atlas.restriction,`Atlas.fibres,`Atlas.uniquelyBest,`Atlas.ratio,`Atlas.robustMargin,`Atlas.escaping,`ScalarExt.residual,`ScalarExt.graph,`ScalarExt.energy,`ScalarExt.average,`ScalarExt.inc,`ScalarExt.stepOrbit,`ZeroExt.zeroSlope,`ZeroExt.vanishes]
  let impRules := [`Atlas.many,`Atlas.up,`Atlas.orth,`Atlas.weak,`Atlas.restrict,`Atlas.detFree,
    `Atlas.signInj,`Atlas.positiveTarget,`Atlas.exactInj,`Atlas.stableGap,`Atlas.gramStable,
    `Atlas.gramLower,`Atlas.lowerSpark,`Atlas.gramHalf,`Atlas.ripSpark,`ScalarExt.lip,`ScalarExt.step]
  for name in iffRules ++ impRules ++ [`Atlas.ray,`Atlas.endpoint,`Atlas.thresholdForm,`Atlas.coordinate,`Atlas.diff,`CalcProx.change,`CalcProx.quadratic,`CalcProx.shift,`CalcProx.scale,`CalcProx.reflect,`Atlas.fixedOptimal,`ScalarExt.reflection_counter] do
    let some (.thmInfo thm) := (← getEnv).find? name | throwError "not theorem {name}"
    let axs ← collectAxioms name
    unless axs.all (fun a => [`propext,`Quot.sound,`Classical.choice].contains a) do
      throwError "unexpected axioms for {name}: {axs}"
    IO.println s!"CHECK {name}"
    if iffRules.contains name || impRules.contains name then
      liftTermElabM do
        let imp := impRules.contains name
        let arity := thm.type.getForallArity - (if imp then 1 else 0)
        forallBoundedTelescope thm.type (some arity) fun xs body => do
          let (l,r) ← if imp then do
              unless body.isArrow do throwError "expected implication"
              pure (body.bindingDomain!,body.bindingBody!)
            else do
              unless body.isAppOfArity ``Iff 2 do throwError "expected iff"
              pure (body.getAppArgs[0]!,body.getAppArgs[1]!)
          unless l.getAppArgs == r.getAppArgs && l.getAppArgs == xs.extract 0 (if arity == 1 then 1 else 4) do
            throwError "parameter mismatch {name}"
          let some a := l.getAppFn.constName? | throwError "bad source"
          let some b := r.getAppFn.constName? | throwError "bad destination"
          let mut conds := ""
          for x in xs.extract (if arity == 1 then 1 else 4) arity do
            let ty ← inferType x
            let some c := ty.getAppFn.constName? | throwError "bad condition"
            conds := conds ++ " " ++ toString c
          IO.println s!"LINK {name} {imp} {a} {b}{conds}"
