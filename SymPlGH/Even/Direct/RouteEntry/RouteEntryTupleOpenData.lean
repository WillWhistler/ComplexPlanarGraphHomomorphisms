module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryTupleOpen
public import SymPlGH.Util.KernelGoals

/-!
# An elaboration helper for the premises of the entries of the route

`tuple_data% O` is the data `RouteEntryTupleOpen.data` of premises `O` at the arguments of the type of `O`; their
agreement with the binders is checked by the kernel.
-/

@[expose] public section

namespace SymPlGH.Record.Direct

open Lean Elab Tactic Meta

/-- `tuple_data% O`: for `O` of type `RouteEntryTupleOpen a₁ … aₙ` (up to unfolding definitions), the term
`RouteEntryTupleOpen.data a₁ … aₙ O`, its arguments read off the type of `O`; their agreement with the binders is
checked by the kernel. -/
syntax (name := tupleDataOf) "tuple_data% " term:max : term

@[term_elab tupleDataOf, inherit_doc tupleDataOf]
meta def elabTupleDataOf : Term.TermElab := fun stx _ => do
  let o ← Term.elabTerm stx[1] none
  Term.synthesizeSyntheticMVarsNoPostponing
  let o ← instantiateMVars o
  let mut ty ← instantiateMVars (← inferType o)
  while !ty.getAppFn.isConstOf ``RouteEntryTupleOpen do
    let some ty' ← unfoldDefinition? ty | throwError "tuple_data%: the type is not `RouteEntryTupleOpen`"
    ty := ty'.headBeta
  let .const _ us := ty.getAppFn | throwError "tuple_data%: the type is not an application of a constant"
  let f := mkConst ``RouteEntryTupleOpen.data us
  let e := mkAppN f (ty.getAppArgs.push o)
  let _ ← inferType e
  return e

end SymPlGH.Record.Direct
