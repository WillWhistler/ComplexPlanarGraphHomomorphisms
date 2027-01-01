module

public import SymPlGH.Bridge.PottsSourceOrderedPresentation
public import SymPlGH.Source.Map.MapOrderedRowsRawFields
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListLength

/-!
# Source-paid arity and ordered-port tables

The ordered map-to-shape conversion stores both each vertex's degree
and its cyclic port row. The port rows already come from the official
source word; this standard TM2 measures their physical framed lengths
and pairs the degree row with the unchanged port table.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem
open SymPlGH.Source
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_pottsSourceOrderedArityProgram := natBitEncoding
abbrev NL_pottsSourceOrderedArityProgram := listBitEncoding N_pottsSourceOrderedArityProgram
private abbrev NLL := listBitEncoding NL_pottsSourceOrderedArityProgram

/-- The polynomial-time program sending `input` to `(pottsSourceOrderedPortRowsProgram.run
    input).map List.length`. -/
noncomputable def pottsSourceOrderedArityProgram :
    Program PlanarPottsInput (List ℕ)
      pottsInputBitEncoding NL_pottsSourceOrderedArityProgram :=
  (mapFramedList (lengthFramedList N_pottsSourceOrderedArityProgram)).comp
    pottsSourceOrderedPortRowsProgram

/-- The arity program lists the lengths of the ordered port rows. -/
@[simp] theorem pottsSourceOrderedArityProgram_run
    (input : PlanarPottsInput) :
    pottsSourceOrderedArityProgram.run input =
      (pottsSourceOrderedPortRowsProgram.run input).map List.length := by
  rfl

end SymPlGH.Bridge
