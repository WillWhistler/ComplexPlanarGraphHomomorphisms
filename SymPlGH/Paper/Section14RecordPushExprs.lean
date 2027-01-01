module

public import SymPlGH.Paper.Section14RecordFormsNodes

/-!
# Expression nodes appended to a record (proof of Lemma 14.23)

Appending the expression nodes `es` to a record appends them to its list of expressions (`Record.pushExprs_exprs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

theorem Record.pushExprs_exprs (r : Record) : ∀ es : List ENode, (r.pushExprs es).exprs = r.exprs ++ es
  | [] => by simp [Record.pushExprs]
  | e :: es => by
    rw [Record.pushExprs, Record.pushExprs_exprs _ es]
    simp [Record.pushExpr]

end SymPlGH.Paper.Section14Record
