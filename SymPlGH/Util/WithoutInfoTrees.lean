module

public import Lean

/-!
# Elaborating a command without info trees

`without_info_trees cmd` elaborates the command `cmd` with the recording of info trees switched off. The declarations
and the kernel checks are unchanged; only the elaboration information for the language server (hovers, go to
definition, references inside `cmd`) is not kept: in an editor, hovers and go to definition do not work inside a
wrapped command, and its references are not indexed. Linters that read info trees (`linter.unusedTactic`,
`linter.unreachableTactic`) see no tactics run in a wrapped command and are switched off in the files using it.

The references of a module (its `.ilean`) are collected from its info trees, and every node of a constant there costs a
scan of the names of all modules of the import closure. In large declarations stated and proved through many local
notations, the elaborated notation expansions give hundreds of thousands of such nodes, so the references cost more
than the elaboration itself. Large declarations of this kind are elaborated with `without_info_trees`.
-/

@[expose] public meta section

namespace SymPlGH

open Lean Elab Command

/-- `without_info_trees cmd`: elaborate `cmd` without recording info trees. -/
syntax (name := withoutInfoTrees) "without_info_trees " command : command

/-- Elaborate a command with info trees disabled. -/
@[command_elab withoutInfoTrees, inherit_doc withoutInfoTrees]
def elabWithoutInfoTrees : CommandElab
  | `(without_info_trees $cmd:command) => withEnableInfoTree false (elabCommand cmd)
  | _ => throwUnsupportedSyntax

end SymPlGH
