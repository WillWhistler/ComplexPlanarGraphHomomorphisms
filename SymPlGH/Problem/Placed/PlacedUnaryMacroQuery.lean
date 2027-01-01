module

public import SymPlGH.Problem.Placed.PlacedUnaryMacroTables
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedPendantFiniteQuery
public import SymPlGH.Problem.TwoSorted.TwoSortedSingletonMacroAdapter

/-!
# A closed query with the original unary roster

The literal local label chooses one padded original template.
The recovery program multiplies the oracle answer by a fixed
scalar inverse for each original vertex.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.PlacedUnaryMacroTables

open PlanarCounting.Statement
open SymPlGH SymPlGH.Bridge SymPlGH.Complexity.Structured SymPlGH.Reduction.Exact
open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {A : PlacedUnaryPalette R} (W : PlacedUnaryMacroTables A)

local notation "R'" => A.residuePalette
local notation "Q" => A.presentation
private abbrev valueBits (F : ExactFieldPresentation) : BitEncoding F.K :=
  valueBitEncoding F.toValueCodecPresentation

local notation "VBits" => valueBits P.field

private def choices (input : SingleResidueInput R') :
    LabelledMacroPlaneInput A.leftFields.length A.rightFields.length :=
  input.toLabelledMacroPlaneInput

private def paidValue (input : SingleResidueInput R') : P.field.K :=
  singleResidueValue (P := Q) R' input

end SymPlGH.TwoSorted.PlacedUnaryMacroTables
