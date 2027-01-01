module

public import SymPlGH.Util.InlineProofs

/-!
# Definitions added with their proofs in place and shared

`with_shared_proofs_inline cmd` elaborates the definition `cmd`, writes the auxiliary proofs of the current module in
place, makes equal subterms one shared term (`ShareCommon.shareCommon'`), and adds the definition once, so that its
statement carries the same instance terms as its uses elsewhere and the kernel checks it once.
-/

@[expose] public section

namespace SymPlGH

open Lean Elab Command

/-- `with_shared_proofs_inline cmd`: elaborate the definition `cmd`, then add it with its auxiliary proofs written in
place. -/
syntax (name := withSharedProofsInline) "with_shared_proofs_inline " command : command

/-- Elaborate a command keeping the proofs of its auxiliary definitions in place and sharing common
    subterms. -/
@[command_elab withSharedProofsInline, inherit_doc withSharedProofsInline]
meta def elabWithSharedProofsInline : CommandElab
  | `(with_shared_proofs_inline $cmd:command) => do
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
      | throwError "with_shared_proofs_inline: expected exactly one definition, got {defs.map (·.1)}"
    -- auxiliary proofs of this module only: those of imported modules stay, as in a theorem statement
    let value := inlineAuxProofs env (fun n => isAuxProofName n && (env.getModuleIdxFor? n).isNone) di.value
    -- Restore sharing of equal subterms after inlining the auxiliary proofs.
    let value := ShareCommon.shareCommon' value
    let doc ← findSimpleDocString? env name
    let declRanges ← findDeclarationRanges? name
    let red := getReducibilityStatusCore env name
    let nc := isNoncomputable env name
    let exposed := isExposedDefn env name
    if (← liftCoreM <| Meta.MetaM.run' <| Meta.isInstance name) then
      throwError "with_shared_proofs_inline: instances are not supported"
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
