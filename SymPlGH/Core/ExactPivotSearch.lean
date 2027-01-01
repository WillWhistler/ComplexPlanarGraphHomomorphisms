module

public import SymPlGH.Core.ExactPivotEchelon

/-!
# Deterministic coordinate search and basis extension

A supplied finite list enumerating the coordinate type makes first
nonzero pivot search executable. The resulting one-vector basis
update preserves echelon form, spans the input, and grows by at most
one row. An exact coordinate order must be supplied by the caller;
`Finset.toList` is noncomputable in Lean and is not used here.

The public fixed-presentation TM2 and rational-coordinate height
bounds remain separate.
-/

@[expose] public section

namespace SymPlGH

variable {F I : Type} [Field F] [DecidableEq F]

/-- A proof-carrying executable search, convenient when the pivot
is immediately used to extend a certified echelon basis. -/
def firstNonzeroCertified?
    (vector : I → F) : List I → Option {i : I // vector i ≠ 0}
  | [] => none
  | i :: rest =>
      if h : vector i ≠ 0 then some ⟨i, h⟩
      else firstNonzeroCertified? vector rest

end SymPlGH
