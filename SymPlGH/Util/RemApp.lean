module

public import Lean

/-!
# Constants applied at the arguments of a hypothesis, matched by binder name

`rem_app% f h` applies the constant `f` to the arguments of the type of `h` (an application of a constant whose
binders bear the same names as the leading binders of `f`), matched by binder name; instance binders that no argument
names are synthesized.
-/

@[expose] public meta section

namespace SymPlGH

open Lean Elab Term Meta in
/-- `rem_app% f h`: apply the constant `f` to the arguments of the type of `h` (an application of a constant whose
binders bear the same names as the leading binders of `f`), matched by binder name. -/
elab "rem_app% " f:ident h:term : term => do
  let hE ← elabTerm h none
  let hT := (← instantiateMVars (← inferType hE)).consumeMData
  let some sName := hT.getAppFn.constName? | throwError "rem_app%: the type of the argument is not an application"
  let args := hT.getAppArgs
  let sInfo ← getConstInfo sName
  let names ← forallBoundedTelescope sInfo.type (some args.size) fun xs _ =>
    xs.mapM fun x => x.fvarId!.getUserName
  let mut m : Std.HashMap Lean.Name Lean.Expr := {}
  for i in [0:min names.size args.size] do
    m := m.insert names[i]! args[i]!
  let fName ← realizeGlobalConstNoOverloadWithInfo f
  let mut e ← mkConstWithFreshMVarLevels fName
  let mut ty ← inferType e
  repeat
    match ty with
    | .forallE n d b bi =>
      match m.get? n with
      | some a => e := mkApp e a; ty := b.instantiate1 a
      | none =>
        if bi.isInstImplicit then
          let a ← synthInstance (d.instantiateRevRange 0 0 #[])
          e := mkApp e a; ty := b.instantiate1 a
        else break
    | _ => break
  return e

end SymPlGH
