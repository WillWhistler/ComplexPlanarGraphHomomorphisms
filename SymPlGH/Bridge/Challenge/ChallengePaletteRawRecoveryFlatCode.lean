module

public import SymPlGH.Bridge.Challenge.ChallengePaletteRawRecoveryVertexRows
public import SymPlGH.Complexity.Structured.FramedListLength

/-!
# Flat recovered code

The edge-count field and both complete flat row families use the same
standard-machine input encoding. Their bundled output is byte-identical to
the dependent `RawCode` recovery on valid source codes.
-/

@[expose] public section

namespace SymPlGH.Bridge
open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Diagram
open SymPlGH.Statement
open SymPlGH.Bridge.ClosedPortTableUniform

/-- Complete proof-free recovered code data on every labelled source code. -/
def recoveredFlatCodeByTables
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    ℕ × (List FlatRow × List FlatRow) :=
  ((falseSidePortFlags code).length,
    (sideRankRowsCode false code, sideRankRowsCode true code))

/-- A standard TM2 for the flat recovered edge count and both row lists. -/
noncomputable def recoveredFlatCodeProgram :
    Program (LabelledCode (fun _ => Bool × ℕ))
      (ℕ × (List FlatRow × List FlatRow))
      closedLabelledRawBackedBitEncoding flatCodeEncoding :=
  (((lengthFramedList natBitEncoding).comp
      falseSidePortFlagsProgram).fanout
    ((sideRankRowsCodeProgram false).fanout
      (sideRankRowsCodeProgram true))).transport
        recoveredFlatCodeByTables (fun _ => rfl)

/-- The computed edge count is the statement's semantic edge count. -/
theorem falseSidePortFlags_length_edgeCount
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    (falseSidePortFlags code).length =
      code.shape.bipartiteEdgeCount (labelledVertexSide code) := by
  simpa [falseSidePortFlags] using
    orderedFalsePortFrames_length_edgeCount code

/-- The complete flat machine output matches dependent recovery exactly. -/
theorem recoveredFlatCodeByTables_eq_flattenCode
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : code.shape.IsBipartite (labelledVertexSide code)) :
    recoveredFlatCodeByTables code =
      flattenCode (recoverClosedRawCode code hwell hclosed hbipartite) := by
  apply Prod.ext
  · exact falseSidePortFlags_length_edgeCount code
  · apply Prod.ext
    · exact sideRankRowsCode_false_eq_recovered code hwell hclosed hbipartite
    · exact sideRankRowsCode_true_eq_recovered code hwell hclosed hbipartite

end SymPlGH.Bridge
