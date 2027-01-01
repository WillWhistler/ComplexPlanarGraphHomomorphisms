module

public import SymPlGH.Problem.Numbered.NumberedRootRosterReplay
public import SymPlGH.Problem.Initial.InitialFringeDirectory

/-!
# Execute the original numbered root replay

The entrance takes its allocation register from the original
decoder directory. Every prefix reads the actual core and fits
the budget of the encoded chronological fold.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Algorithm.Pfaffian SymPlGH.TwoSorted
open SymPlGH.Complexity.Structured SymPlGH.Complexity.TM2ThreadedListFold

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} (D : FramedProductData P R)

abbrev Input_framedNumberedRootReplay := FieldedNonzeroConnectedInput D.residuePalette
abbrev I_framedNumberedRootReplay := fieldedNonzeroConnectedInputBits D.residuePalette
private abbrev graph (x : Input_framedNumberedRootReplay D) := x.val.val.val.val.graph
private abbrev source (x : Input_framedNumberedRootReplay D) := publicBlockFaceMap (graph D x)
private abbrev sites (x : Input_framedNumberedRootReplay D) := (graph D x).val.leftVertices + (graph D x).val.rightVertices
private abbrev trace (x : Input_framedNumberedRootReplay D) := (fieldedEvenCheckerboardTraceProgram D.residuePalette).run x.val.val
private abbrev prefixAt (x : Input_framedNumberedRootReplay D) (clock : ℕ) :=
  fieldedEvenCheckerboardSchedulePrefix D.residuePalette x.val.val (List.replicate clock ())
abbrev State_framedNumberedRootReplay := numberedRootRosterBits
private abbrev advance := fieldedCheckerboardNumberedRootMoveProgram

/-- Start the counted table at the first free directory numeral. -/
def framedInitialNumberedRootRosterProgram : Program (Input_framedNumberedRootReplay D) NumberedRootRoster (I_framedNumberedRootReplay D) State_framedNumberedRootReplay :=
  let directory := (projectFirst (listBitEncoding natBitEncoding) (listBitEncoding boolBitEncoding)).comp
    (framedInitialFringeDirectoryProgram D)
  (fieldedInitialDecoratedRootContourProgram D.residuePalette).fanout ((lengthFramedList natBitEncoding).comp directory)

attribute [local irreducible] publicBoundaryDiscMap fieldedEvenCheckerboardTraceProgram
  fieldedCheckerboardNumberedRootMoveProgram

end SymPlGH.Record
