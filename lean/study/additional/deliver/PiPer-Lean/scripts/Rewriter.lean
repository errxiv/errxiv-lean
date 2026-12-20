/- Whitelist of reversible local changes. The proof never invokes a theorem
   about the input subject; all propositions are opaque to these rewrites.
   Input order and quantifier domains must agree. -/
namespace LocalRewrite
open Lean Meta

theorem redundant (p : Prop) : (p ∧ True) ↔ p := by simp
theorem mirror (p q : Prop) : (p ↔ q) ↔ (q ↔ p) := Iff.comm

partial def certify (q p : Expr) : MetaM (Option Expr) := do
  if ← isDefEq q p then
    return some (← mkAppOptM (Name.str (Name.mkSimple "Iff") "rfl") #[some q])
  if q.isAppOfArity (Name.mkSimple "And") 2 && q.appArg!.isConstOf (Name.mkSimple "True") then
    if ← isDefEq q.appFn!.appArg! p then
      return some (← mkAppM (Name.str (Name.mkSimple "LocalRewrite") "redundant") #[p])
  if q.isAppOfArity (Name.mkSimple "Iff") 2 && p.isAppOfArity (Name.mkSimple "Iff") 2 then
    let a := q.appFn!.appArg!
    let b := q.appArg!
    if ← isDefEq a p.appArg! then
      if ← isDefEq b p.appFn!.appArg! then
        return some (← mkAppM (Name.str (Name.mkSimple "LocalRewrite") "mirror") #[a,b])
  if q.isForall && p.isForall then
    unless ← isDefEq q.bindingDomain! p.bindingDomain! do return none
    return ← withLocalDeclD p.bindingName! p.bindingDomain! fun x => do
      let some inner ← certify (q.bindingBody!.instantiate1 x) (p.bindingBody!.instantiate1 x)
        | return none
      let fn ← mkLambdaFVars #[x] inner
      return some (← mkAppM (Name.mkSimple "forall_congr'") #[fn])
  return none

def checked (q p : Expr) (label : Name) (ps : List Name) : MetaM Bool := do
  let some proof ← certify q p | return false
  let e ← instantiateMVars proof
  let ty := mkApp2 (mkConst (Name.mkSimple "Iff")) q p
  if e.hasMVar || e.hasFVar then throwError "unresolved conversion"
  check e
  unless ← isDefEq (← inferType e) ty do throwError "invalid conversion"
  addDecl (.thmDecl { name := label, type := ty, levelParams := ps, value := e })
  let ax ← collectAxioms label
  unless ax.all (fun a => a == Name.mkSimple "propext" || a == Name.str (Name.mkSimple "Classical") "choice" ||
    a == Name.str (Name.mkSimple "Quot") "sound") do throwError "axiom mismatch"
  return true

end LocalRewrite

