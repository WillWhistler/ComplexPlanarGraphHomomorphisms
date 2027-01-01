module

public import SymPlGH.Even.Direct.RouteEntry.RouteEntryLedgerOpen

/-!
# Fields of the open ledger of a route entry

`ledgerleaf% o x`: for `o : RouteEntryLedgerOpen …`, the field `o.hleafNodesL x`, built from the arguments of the
type of `o` as they stand, so that the parameters of the ledger are not unified again.
-/

@[expose] public section

namespace SymPlGH

open Lean Meta Elab Term SymPlGH.Record.Direct in
/-- `ledgerleaf% o x`: the field `RouteEntryLedgerOpen.hleafNodesL` of the ledger `o` at the input `x`, applied to the
arguments of the type of `o` as they stand; the kernel checks the application. -/
elab "ledgerleaf% " o:ident x:ident : term => do
  let o ← elabTerm o none
  let x ← elabTerm x none
  let ty ← instantiateMVars (← inferType o)
  unless ty.isAppOf ``RouteEntryLedgerOpen do throwError "ledgerleaf%: not an open ledger of a route entry"
  return mkAppN (mkConst ``RouteEntryLedgerOpen.hleafNodesL ty.getAppFn.constLevels!) (ty.getAppArgs ++ #[o,x])

end SymPlGH
