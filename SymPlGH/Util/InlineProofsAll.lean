module

public import SymPlGH.Util.InlineProofs

/-!
# Definitions with their proofs in place, matchers kept

`with_proofs_inline_all cmd` is `with_proofs_inline cmd` for a definition whose elaboration also adds the matchers of
its `match` expressions (`f.match_k`): the definition and its matchers are added afresh with every auxiliary proof
(`_proof_k`) of the current module written back in place, the matchers with their matcher information, and the
auxiliary lemmas are not kept. The first elaboration is not checked by the kernel (`debug.skipKernelTC`); every
declaration that is kept is added afresh and fully checked by the kernel.
-/

@[expose] public section

namespace SymPlGH

open Lean Elab Command

/-- `with_proofs_inline_all cmd`: elaborate the definition `cmd`, then add it and its matchers with their auxiliary
proofs written in place. -/
syntax (name := withProofsInlineAll) "with_proofs_inline_all " command : command

@[command_elab withProofsInlineAll, inherit_doc withProofsInlineAll]
meta def elabWithProofsInlineAll : CommandElab
  | `(with_proofs_inline_all $cmd:command) => do
    let env0 ← getEnv
    let before := env0.constants.map₂
    let errs := (← get).messages.hasErrors
    withScope (fun sc => { sc with opts := debug.skipKernelTC.set sc.opts true }) (elabCommand cmd)
    if (← get).messages.hasErrors && !errs then
      setEnv env0
      return
    let env ← getEnv
    let added := env.constants.map₂.toList.filter fun (n, _) => !before.contains n
    let matchers := added.filter fun (n, ci) => ci.isDefinition && Meta.isMatcherCore env n
    let defs := added.filter fun (n, ci) => ci.isDefinition && !isAuxProofName n && !Meta.isMatcherCore env n
    let [(name, .defnInfo di)] := defs
      | throwError "with_proofs_inline_all: expected exactly one definition, got {defs.map (·.1)}"
    let isAux := fun n => isAuxProofName n && (env.getModuleIdxFor? n).isNone
    let doc ← findSimpleDocString? env name
    let declRanges ← findDeclarationRanges? name
    let red := getReducibilityStatusCore env name
    let nc := isNoncomputable env name
    let exposed := isExposedDefn env name
    if (← liftCoreM <| Meta.MetaM.run' <| Meta.isInstance name) then
      throwError "with_proofs_inline_all: instances are not supported"
    setEnv env0
    for (mn, mci) in matchers do
      let .defnInfo mdi := mci | throwError "with_proofs_inline_all: matcher {mn} is not a definition"
      let some info := Meta.getMatcherInfoCore? env mn | throwError "with_proofs_inline_all: no matcher info {mn}"
      let mdi := { mdi with value := inlineAuxProofs env isAux mdi.value }
      liftCoreM <| addDecl (.defnDecl mdi) (forceExpose := isExposedDefn env mn)
      Meta.Match.addMatcherInfo mn info
      liftCoreM <| setReducibilityStatus mn (getReducibilityStatusCore env mn)
      try liftCoreM <| compileDecl (.defnDecl mdi)
      catch _ => modifyEnv (addNoncomputable · mn)
    let value := inlineAuxProofs env isAux di.value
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
