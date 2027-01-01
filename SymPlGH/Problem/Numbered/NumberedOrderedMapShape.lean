module

public import SymPlGH.Problem.Numbered.NumberedOrderedMapFields
public import SymPlGH.Complexity.Structured.FramedListSingleton

/-!
# Closed raw shape from the numbered map

The attachment field and ordered port rows determine a closed half-edge
shape with its original pairing and dart numbering. The writer emits
exactly the standard raw shape encoding.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Bridge SymPlGH.Diagram SymPlGH.Algorithm.Pfaffian
open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_numberedOrderedMapShape := natBitEncoding
abbrev Row_numberedOrderedMapShape := listBitEncoding N_numberedOrderedMapShape
abbrev Rows_numberedOrderedMapShape := listBitEncoding Row_numberedOrderedMapShape
abbrev Tables_numberedOrderedMapShape := prodBitEncoding Row_numberedOrderedMapShape Row_numberedOrderedMapShape
abbrev Fragment := Program (List ℕ × List ℕ) (List (List ℕ)) Tables_numberedOrderedMapShape Rows_numberedOrderedMapShape

abbrev arityProgram : Program (List ℕ) (List ℕ) Row_numberedOrderedMapShape Row_numberedOrderedMapShape :=
  (mapFramedList (lengthFramedList N_numberedOrderedMapShape)).comp numberedMapPortRowsProgram

/-- The literal raw closed shape corresponding to the two numbered rows. -/
def numberedMapRawShape (tables : List ℕ × List ℕ) : RawShapeCode where
  flag_count := tables.1.length
  vertexCount := (numberedMapPortRowsProgram.run tables.1).length
  boundaryCount := 0
  attach := numberedMapAttachmentProgram.run tables.1
  pairing := tables.2
  arity := arityProgram.run tables.1
  portFlag := numberedMapPortRowsProgram.run tables.1
  boundaryFlag := []
  circles := 0

def NumberedOrderedMapShape.wrapRow (program : Program (List ℕ × List ℕ) (List ℕ) Tables_numberedOrderedMapShape Row_numberedOrderedMapShape) : Fragment :=
  (singletonFramedList Row_numberedOrderedMapShape).comp program
open NumberedOrderedMapShape

def NumberedOrderedMapShape.wrapCount (program : Program (List ℕ × List ℕ) ℕ Tables_numberedOrderedMapShape N_numberedOrderedMapShape) : Fragment :=
  wrapRow ((singletonFramedList N_numberedOrderedMapShape).comp program)

def appendRows (first last : Fragment) : Fragment :=
  (appendFramedList Row_numberedOrderedMapShape).comp (first.fanout last)

def numberedMapShapeSerialisation : Fragment := by
  let rotation := projectFirst Row_numberedOrderedMapShape Row_numberedOrderedMapShape
  let rows := numberedMapPortRowsProgram.comp rotation
  let flag_count := wrapCount ((lengthFramedList N_numberedOrderedMapShape).comp rotation)
  let vertexCount := wrapCount ((lengthFramedList Row_numberedOrderedMapShape).comp rows)
  let header := appendRows flag_count (appendRows vertexCount (constant Tables_numberedOrderedMapShape Rows_numberedOrderedMapShape [[0],[0]]))
  let attach := wrapRow (numberedMapAttachmentProgram.comp rotation)
  let pairing := wrapRow (projectSecond Row_numberedOrderedMapShape Row_numberedOrderedMapShape)
  let arity := wrapRow (arityProgram.comp rotation)
  let body := appendRows attach (appendRows pairing (appendRows arity (constant Tables_numberedOrderedMapShape Rows_numberedOrderedMapShape [[]])))
  exact appendRows header (appendRows body rows)

theorem numberedMapShapeSerialisation_run (tables : List ℕ × List ℕ) :
    numberedMapShapeSerialisation.run tables = (numberedMapRawShape tables).serialise := by
  simp only [numberedMapShapeSerialisation,wrapCount,wrapRow,appendRows,Program.comp_run,Program.fanout_run,
    appendFramedList_run,singletonFramedList_run,lengthFramedList_run,projectFirst_run,projectSecond_run,
    constant_run,numberedMapRawShape,RawShapeCode.serialise]
  rfl

/-- Assemble and encode the complete closed raw record. -/
def numberedMapRawShapeProgram :
    Program (List ℕ × List ℕ) RawShapeCode Tables_numberedOrderedMapShape RawShapeCode.bitEncoding where
  run := numberedMapRawShape
  outputSize := PolynomialOutputSize.transport_encoding (inputMap := id) (function := numberedMapRawShape)
    (fun _ => rfl) (fun source => by rw [numberedMapShapeSerialisation_run]; rfl)
    numberedMapShapeSerialisation.outputSize
  polytime := PolytimeComputable.transport_encoding (inputMap := id) (function := numberedMapRawShape)
    (fun _ => rfl) (fun source => by rw [numberedMapShapeSerialisation_run]; rfl)
    numberedMapShapeSerialisation.polytime

private theorem serialise_injective : Function.Injective RawShapeCode.serialise := by
  intro first last same
  exact Option.some.inj ((RawShapeCode.deserialise_serialise first).symm.trans
    ((congrArg RawShapeCode.deserialise same).trans (RawShapeCode.deserialise_serialise last)))

/-- The raw record is exactly the canonical ordered presentation of
the supplied map, even when the map is disconnected. -/
theorem numberedMapRawShapeProgram_exact (code : MapCode) (well : code.WellFormed) :
    numberedMapRawShapeProgram.run (markerMapNumericTables code) =
      RawShapeCode.ofShapeCode (code.canonicalOrderedRowsCertificate well).toPresentation.toShapeCode := by
  let cert := code.canonicalOrderedRowsCertificate well
  have shape : (markerMapNumericTables code).1.length = code.dartCount := List.length_ofFn
  have recorded := numberedMapPortRowsProgram_exact code well
  have ports : numberedMapPortRowsProgram.run (markerMapNumericTables code).1 =
      (RawShapeCode.ofShapeCode cert.toPresentation.toShapeCode).portFlag :=
    recorded.trans cert.rawShape_portFlag.symm
  have arities : arityProgram.run (markerMapNumericTables code).1 =
      (RawShapeCode.ofShapeCode cert.toPresentation.toShapeCode).arity := by
    change (numberedMapPortRowsProgram.run (numericSuccessorTable code.rotation)).map List.length = _
    rw [recorded,cert.rawShape_arity,List.map_map]
    apply List.map_congr_left
    intro row _
    exact List.length_map _
  have tags : numberedMapAttachmentProgram.run (markerMapNumericTables code).1 =
      (RawShapeCode.ofShapeCode cert.toPresentation.toShapeCode).attach := numberedMapAttachmentProgram_exact code well
  have vertices : (numberedMapPortRowsProgram.run (markerMapNumericTables code).1).length =
      cert.toPresentation.vertexCount := by
    change (numberedMapPortRowsProgram.run (numericSuccessorTable code.rotation)).length = cert.rows.length
    rw [recorded,List.length_map]
  have paired : (markerMapNumericTables code).2 =
      (RawShapeCode.ofShapeCode cert.toPresentation.toShapeCode).pairing := by
    simp only [RawShapeCode.ofShapeCode,MapOrderedShapePresentation.toShapeCode,markerMapNumericTables,List.map_ofFn]
    rfl
  apply serialise_injective
  simp only [numberedMapRawShapeProgram,numberedMapRawShape,RawShapeCode.serialise]
  rw [shape,vertices,tags,paired,arities,ports]
  rfl

end SymPlGH.Record
