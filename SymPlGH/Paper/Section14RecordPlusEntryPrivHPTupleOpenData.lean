module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryTupleOpenData
public import SymPlGH.Paper.Section14RecordPlusEntryPrivHPTupleOpen

/-!
# The data of premises of an entry at a tuple, the probe hypotheses read at an auxiliary coupon matrix

`tuple_dataA% O` is the data `RouteEntryTupleOpenA.data` of premises `O` at the arguments of the type of `O`; the
agreement of the types is checked by the kernel.
-/

@[expose] public section

namespace SymPlGH.Record.Direct

open Lean Elab Tactic Meta

/-- `tuple_dataA% O`: for `O` of type `RouteEntryTupleOpenA a₁ … aₙ` (up to unfolding definitions), the term
`RouteEntryTupleOpenA.data a₁ … aₙ O`, its arguments read off the type of `O`; their agreement with the binders is
checked by the kernel. -/
syntax (name := tupleDataOfA) "tuple_dataA% " term:max : term

@[term_elab tupleDataOfA, inherit_doc tupleDataOfA]
meta def elabTupleDataOfA : Term.TermElab := fun stx _ => do
  let o ← Term.elabTerm stx[1] none
  Term.synthesizeSyntheticMVarsNoPostponing
  let o ← instantiateMVars o
  let mut ty ← instantiateMVars (← inferType o)
  while !ty.getAppFn.isConstOf ``RouteEntryTupleOpenA do
    let some ty' ← unfoldDefinition? ty | throwError "tuple_dataA%: the type is not `RouteEntryTupleOpenA`"
    ty := ty'.headBeta
  let .const _ us := ty.getAppFn | throwError "tuple_dataA%: the type is not an application of a constant"
  let f := mkConst ``RouteEntryTupleOpenA.data us
  let e := mkAppN f (ty.getAppArgs.push o)
  let _ ← inferType e
  return e

end SymPlGH.Record.Direct
