module

public import SymPlGH.Core.Native.NativeMixedNumericDartProgram
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Source-paid signed native endpoint rows

For a fixed finite palette, each numeric vertex label determines its
slot variance. This writer tags every signed port by its old vertex
ID, preserving source vertex and slot order. The result is a framed
table used by the W4 residual/connector selector. On malformed rows
it retains the same explicit default variance as the reused mixed
dart writer.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_numericNativeSignedEndpointRowsProgram := natBitEncoding
abbrev B_numericNativeSignedEndpointRowsProgram := boolBitEncoding
abbrev NB_numericNativeSignedEndpointRowsProgram := prodBitEncoding N_numericNativeSignedEndpointRowsProgram B_numericNativeSignedEndpointRowsProgram
abbrev R_numericNativeSignedEndpointRowsProgram := numericRowBitEncoding
abbrev NumericNativeSignedEndpointRowsProgram.LR := listBitEncoding R_numericNativeSignedEndpointRowsProgram
open NumericNativeSignedEndpointRowsProgram
abbrev NBR := prodBitEncoding N_numericNativeSignedEndpointRowsProgram R_numericNativeSignedEndpointRowsProgram
abbrev Dart_numericNativeSignedEndpointRowsProgram := prodBitEncoding NB_numericNativeSignedEndpointRowsProgram N_numericNativeSignedEndpointRowsProgram
abbrev NumericNativeSignedEndpointRowsProgram.LDart := listBitEncoding Dart_numericNativeSignedEndpointRowsProgram

/-- One signed wire end and its old source vertex number. -/
abbrev NumericNativeSignedVertexEnd := (ℕ × Bool) × ℕ

/-- The signed endpoint rows of the vertices. -/
def numericNativeSignedVertexEnds
    (profiles : List (List Bool))
    (rows : List NumericRow) :
    List NumericNativeSignedVertexEnd :=
  (rows.mapIdx fun vertex row =>
    (numericMixedDartRow profiles row).map
      fun dart => (dart, vertex)).flatten

/-- A row client tagging every signed port with the physically
enumerated old vertex ID. -/
noncomputable def numericNativeSignedVertexRowProgram
    (profiles : List (List Bool)) :
    Program (ℕ × NumericRow) (List NumericNativeSignedVertexEnd)
      NBR LDart := by
  let vertex : Program _ _ NBR N_numericNativeSignedEndpointRowsProgram := projectFirst N_numericNativeSignedEndpointRowsProgram R_numericNativeSignedEndpointRowsProgram
  let row : Program _ _ NBR R_numericNativeSignedEndpointRowsProgram := projectSecond N_numericNativeSignedEndpointRowsProgram R_numericNativeSignedEndpointRowsProgram
  let darts := (numericMixedDartRowProgram profiles).comp row
  exact (retainedWordRow (swapProduct N_numericNativeSignedEndpointRowsProgram NB_numericNativeSignedEndpointRowsProgram)).comp
    (vertex.fanout darts)

/-- The signed vertex row program computes the signed endpoints of a vertex row. -/
@[simp] theorem numericNativeSignedVertexRowProgram_run
    (profiles : List (List Bool))
    (vertex : ℕ) (row : NumericRow) :
    (numericNativeSignedVertexRowProgram profiles).run
        (vertex, row) =
      (numericMixedDartRow profiles row).map
        fun dart => (dart, vertex) := by
  simp [numericNativeSignedVertexRowProgram]

/-- Full source-paid signed endpoint table with a vertex name on
every physical port. All iterations are charged to framed source
vertex/port rows. -/
noncomputable def numericNativeSignedVertexEndsProgram
    (profiles : List (List Bool)) :
    Program (List NumericRow)
      (List NumericNativeSignedVertexEnd)
      LR LDart :=
  (flattenFramedList Dart_numericNativeSignedEndpointRowsProgram).comp
    ((mapFramedList
      (numericNativeSignedVertexRowProgram profiles)).comp
        (enumerateFramedList R_numericNativeSignedEndpointRowsProgram))

/-- `numericNativeSignedVertexEndsProgram` computes `numericNativeSignedVertexEnds`. -/
@[simp] theorem numericNativeSignedVertexEndsProgram_run
    (profiles : List (List Bool))
    (rows : List NumericRow) :
    (numericNativeSignedVertexEndsProgram profiles).run rows =
      numericNativeSignedVertexEnds profiles rows := by
  simp [numericNativeSignedVertexEndsProgram,
    numericNativeSignedVertexEnds,
    List.mapIdx_eq_ofFn, List.map_ofFn,
    Function.comp_def]

end SymPlGH.Bridge
