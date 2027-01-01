module

public import SymPlGH.Problem.Chronological.ChronologicalCutWordDirectory
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Retain the original physical direction row after each cut

The backward arm is emitted first and the forward arm second.
The direction of every original flag stays fixed.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian SymPlGH.Complexity.Structured
open PlanarHom MultiGraph Kasteleyn

abbrev Bits_whiteBigonSuccessorDirections := listBitEncoding boolBitEncoding
abbrev Contact_whiteBigonSuccessorDirections := numericSweptContactBits
abbrev WhiteBigonSuccessorDirections.Contacts := listBitEncoding Contact_whiteBigonSuccessorDirections
open WhiteBigonSuccessorDirections

/-- Emit the two actual direction bits at the same new addresses
as the original old word directory. -/
def whiteBigonSuccessorDirectionsProgram : Program (List Bool × List NumericSweptContact) (List Bool)
    (prodBitEncoding Bits_whiteBigonSuccessorDirections Contacts) Bits_whiteBigonSuccessorDirections :=
  (flattenFramedListFrom boolBitEncoding).comp ((projectFirst Bits_whiteBigonSuccessorDirections Contacts).fanout
    ((mapFramedList (constant Contact_whiteBigonSuccessorDirections Bits_whiteBigonSuccessorDirections [false,true])).comp (projectSecond Bits_whiteBigonSuccessorDirections Contacts)))

end SymPlGH.Record
