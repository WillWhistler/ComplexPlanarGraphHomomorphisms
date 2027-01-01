module

public import Lean

/-!
# Elaborating a term with its metavariables instantiated

`inst% t` elaborates the term `t` against the expected type, solves the pending elaboration problems, and returns the
term with every assigned metavariable instantiated. The resulting term is the one `t` elaborates to.

A declaration header abstracts its binders over the binder types before it instantiates the metavariables of the
header. When a binder type is spelled through notations whose expansions contain functions, elaborating it leaves
metavariables assigned to functions applied to arguments; abstracting over such uninstantiated types reduces these
applications again for every later binder, and the cost grows quickly with the number of such binders. Writing the
binder types as `inst% T` hands the abstraction instantiated types.
-/

@[expose] public meta section

namespace SymPlGH

open Lean Elab Term Meta

/-- `inst% t`: elaborate `t` and return it with its assigned metavariables instantiated. -/
syntax (name := instTerm) "inst% " term : term

/-- Elaborate a term and instantiate all its metavariables. -/
@[term_elab instTerm, inherit_doc instTerm]
def elabInstTerm : TermElab := fun stx expectedType? => do
  let e ← elabTerm stx[1] expectedType?
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

end SymPlGH
