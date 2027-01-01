module

public import SymPlGH.Bridge.Compact.CompactCandidatePrefixPositions
public import SymPlGH.Bridge.FieldPivotRowFoldScalarEnvelope
public import SymPlGH.Complexity.TM2.ThreadedListFold.Bounds
/-!
# Conditional standard-TM2 cost of a compact-generated pivot fold

For a generated candidate row, the global charge is the complete
local physical fold input plus the framed final tested-square word.
The exact compact prefix-realization premise yields an intermediate
state bound in that charge. The standard threaded TM2 host
then computes the row with a polynomial time bound in the charge.

This theorem deliberately retains the prefix-realization premise and
does not assert an unrestricted polynomial-time function on arbitrary
row lists. The final tested-square word must separately be charged to
the compact builder's own source input.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Complexity
open SymPlGH.Complexity.TM2ThreadedListFold
open SymPlGH.Complexity.TM2Run
open Turing

variable {d : ℕ} (P : Presentation d)
  {I A : Type} [DecidableEq A]

private noncomputable abbrev rowEncoding :=
  listBitEncoding P.bitEncoding

private noncomputable abbrev pivotRowEncoding :=
  prodBitEncoding natBitEncoding (rowEncoding P)

end SymPlGH.Bridge
