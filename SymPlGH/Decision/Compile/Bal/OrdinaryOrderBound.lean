module

public import SymPlGH.Decision.Compile.Bal.OrdinaryAmbient
public import SymPlGH.Decision.Compile.Bal.OrdPal.CertMoreComp

/-!
# The order of an ordinary lift is at most the number of colours

Theorem 43.9, with the periodic lift.

Every class of a periodic lift has a positive number of colours, so the class map is onto and the order
of the lift is at most the number of colours (`ordinaryLift_order_le`). For a code denoting an ordinary
edge, that number is the number of rows of the code (`order_le_rows`).

The integers of the ordinary branch read from a code (`ordIntsOf`) take for `q` the larger of the number of
rows and the literal size `nCls^d` of the mixed replica of the code with `d = ordDeg c` digits (`ordQ`), and for `l`
the even period
`ordL`; the leaf length and the sizes of the listed constants, literals and identities are given functions
of the code.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal

variable (pf : SymPlGH.Decision.Compile.Bal.OrdPal.PeriodFn)

open SymPlGH.Assembly SymPlGH.Decision.Run

/-- **The bound `q` of the ordinary branch**: the number of rows of the code and the literal size of its
replica, whichever is larger. -/
def ordQAt (c : SheetCode) : ℕ := max c.rows (OrdPal.qOfAt pf c)

/-- `ordQAt` at the period of the procedure. -/
abbrev ordQ := @ordQAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod

/-- The number of rows of a code is at most its colour count. -/
theorem rows_le_ordQAt (c : SheetCode) : c.rows ≤ ordQAt pf c := le_max_left _ _

/-- The function `ordQ` is computable. -/
theorem ordQ_computableAt : Computable (ordQAt pf) :=
  (Primrec.nat_max.to_comp).comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)).to_comp
    (OrdPal.qOf_computableAt pf)

/-- **The integers of the ordinary branch read from a code** (Theorem 43.9): the even period `l = ordL c`, the
bound `q = ordQ c`, and the leaf length `w`, the count `cnt`, the literal size `litN` and the identity size
`extraN` of the listed data. -/
def ordIntsOfAt (w cnt litN extraN : SheetCode → ℕ) (c : SheetCode) : OrdInts :=
  (OrdPal.ordLAt pf c, ordQAt pf c, w c, cnt c, litN c, extraN c)

/-- `ordIntsOfAt` at the period of the procedure. -/
abbrev ordIntsOf := @ordIntsOfAt SymPlGH.Decision.Compile.Bal.OrdPal.codePeriod

/-- `ordIntsOf` is computable in its arguments. -/
theorem ordIntsOf_computableAt {w cnt litN extraN : SheetCode → ℕ} (hw : Computable w) (hc : Computable cnt)
    (hl : Computable litN) (he : Computable extraN) : Computable (ordIntsOfAt pf w cnt litN extraN) :=
  (OrdPal.Prog.ordL_computableAt pf).pair ((ordQ_computableAt pf).pair (hw.pair (hc.pair (hl.pair he))))

/-- The number of rows of a code is at most the second of its ordinary integers. -/
theorem rows_le_ordIntsOfAt (w cnt litN extraN : SheetCode → ℕ) (c : SheetCode) :
    c.rows ≤ (ordIntsOfAt pf w cnt litN extraN c).2.1 := rows_le_ordQAt pf c

end SymPlGH.Decision.Compile.Bal
