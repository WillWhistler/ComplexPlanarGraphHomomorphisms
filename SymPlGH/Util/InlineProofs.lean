module

public import Lean

/-!
# Definitions with their proofs in place

`with_proofs_inline cmd` elaborates the definition command `cmd` as usual and then adds the definition with every proof
that the elaborator moved into an auxiliary lemma (`_proof_k`) written back in place; the auxiliary lemmas are not
kept. Name, type, universe parameters, reducibility, noncomputability and docstring are unchanged, and the value is
the same term up to unfolding the auxiliary lemmas. The first elaboration is not checked by the kernel
(`debug.skipKernelTC`), and every declaration it adds, the auxiliary lemmas included, is discarded unchecked. The
definition that is kept is added afresh and fully checked by the kernel, once, with its proofs in place; no constant
that remains in the environment escapes the kernel. Each auxiliary lemma would otherwise be checked on its own,
quantified over every binder of the statement above the proof.

For a statement given as a definition (a `Prop`-valued `def`), this makes the unfolded definition syntactically the
statement written out in a theorem, whose type is never abstracted. Without it, the kernel compares each instance proof
in the theorem with the auxiliary lemma that replaced it in the definition, which in large categorical statements costs
far more than the comparison of the statements themselves.
-/

@[expose] public meta section

namespace SymPlGH

open Lean Elab Command

/-- The value `e` with every constant of the current module satisfying `isAux` unfolded and beta-reduced, repeatedly. -/
partial def inlineAuxProofs (env : Environment) (isAux : Name → Bool) (e : Expr) : Expr :=
  let e' := e.replace fun t =>
    match t.getAppFn with
    | .const n us =>
      if isAux n then
        match env.constants.find? n with
        | some (.thmInfo tv) => some ((tv.value.instantiateLevelParams tv.levelParams us).betaRev t.getAppRevArgs)
        | _ => none
      else none
    | _ => none
  if e' == e then e else inlineAuxProofs env isAux e'

/-- Whether the definition `n` of the current module has its value visible to importing modules. -/
def isExposedDefn (env : Environment) (n : Name) : Bool :=
  match (env.setExporting true).find? n with
  | some (.defnInfo _) => true
  | _ => false

/-- An auxiliary proof name: its last component is `_proof_k`. -/
def isAuxProofName (n : Name) : Bool :=
  match n with
  | .str _ s => s.startsWith "_proof_"
  | _ => false

/-- `with_proofs_inline cmd`: elaborate the definition `cmd`, then add it with its auxiliary proofs written in place. -/
syntax (name := withProofsInline) "with_proofs_inline " command : command

/-- Elaborate a command keeping the proofs of its auxiliary definitions in place. -/
@[command_elab withProofsInline, inherit_doc withProofsInline]
def elabWithProofsInline : CommandElab
  | `(with_proofs_inline $cmd:command) => do
    let env0 ← getEnv
    let before := env0.constants.map₂
    let errs := (← get).messages.hasErrors
    withScope (fun sc => { sc with opts := debug.skipKernelTC.set sc.opts true }) (elabCommand cmd)
    if (← get).messages.hasErrors && !errs then
      setEnv env0
      return
    let env ← getEnv
    let added := env.constants.map₂.toList.filter fun (n, _) => !before.contains n
    let defs := added.filter fun (n, ci) => ci.isDefinition && !isAuxProofName n
    let [(name, .defnInfo di)] := defs
      | throwError "with_proofs_inline: expected exactly one definition, got {defs.map (·.1)}"
    -- auxiliary proofs of this module only: those of imported modules stay, as in a theorem statement
    let value := inlineAuxProofs env (fun n => isAuxProofName n && (env.getModuleIdxFor? n).isNone) di.value
    let doc ← findSimpleDocString? env name
    let declRanges ← findDeclarationRanges? name
    let red := getReducibilityStatusCore env name
    let nc := isNoncomputable env name
    let exposed := isExposedDefn env name
    if (← liftCoreM <| Meta.MetaM.run' <| Meta.isInstance name) then
      throwError "with_proofs_inline: instances are not supported"
    setEnv env0
    liftCoreM <| addDecl (.defnDecl { di with value }) (forceExpose := exposed)
    liftCoreM <| setReducibilityStatus name red
    if nc then modifyEnv (addNoncomputable · name)
    else
      try liftCoreM <| compileDecl (.defnDecl { di with value })
      catch _ => modifyEnv (addNoncomputable · name)
    if let some doc := doc then addDocStringCore name doc
    if let some r := declRanges then addDeclarationRanges name r
  | _ => throwUnsupportedSyntax

end SymPlGH
