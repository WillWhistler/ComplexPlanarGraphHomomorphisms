module

public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawEdgeMarkersProgram
public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawShapeFieldsProgram
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Physical compact BLP prefix

The raw shape's ordered arity row pays for vertex markers. The source's
tuple rows pay for their occurrence indices. The label marker frame
is copied unchanged. Wire-end rows are printed separately.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Diagram
open SymPlGH.Complexity.Structured

abbrev N_finiteNetworkFlagRawCompactBLPPrefixProgram := natBitEncoding
abbrev U_finiteNetworkFlagRawCompactBLPPrefixProgram := unitBitEncoding
abbrev FiniteNetworkFlagRawCompactBLPPrefixProgram.LN := listBitEncoding N_finiteNetworkFlagRawCompactBLPPrefixProgram
open FiniteNetworkFlagRawCompactBLPPrefixProgram
abbrev Row_finiteNetworkFlagRawCompactBLPPrefixProgram := prodBitEncoding N_finiteNetworkFlagRawCompactBLPPrefixProgram LN
abbrev FiniteNetworkFlagRawCompactBLPPrefixProgram.LRow := listBitEncoding Row_finiteNetworkFlagRawCompactBLPPrefixProgram
abbrev Raw_finiteNetworkFlagRawCompactBLPPrefixProgram := finiteNetworkFlagRawInputEncoding
abbrev FiniteNetworkFlagRawCompactBLPPrefixProgram.Tail := prodBitEncoding (listBitEncoding U_finiteNetworkFlagRawCompactBLPPrefixProgram) LRow
abbrev FiniteNetworkFlagRawCompactBLPPrefixProgram.VOcc := prodBitEncoding (listBitEncoding U_finiteNetworkFlagRawCompactBLPPrefixProgram) LN
abbrev FiniteNetworkFlagRawCompactBLPPrefixProgram.Prefix := prodBitEncoding VOcc (listBitEncoding U_finiteNetworkFlagRawCompactBLPPrefixProgram)

/-- Unit markers for the physically supplied ordered vertices. -/
noncomputable def finiteNetworkFlagRawVertexMarkersProgram :
    Program FiniteNetworkFlagRawInput (List Unit)
      Raw_finiteNetworkFlagRawCompactBLPPrefixProgram (listBitEncoding U_finiteNetworkFlagRawCompactBLPPrefixProgram) :=
  (finiteNetworkFlagEraseFrameProgram N_finiteNetworkFlagRawCompactBLPPrefixProgram).comp
    ((finiteNetworkShapeFieldProgram 6).comp
      (projectFirst ShapeCode.rawBackedBitEncoding Tail))

/-- The vertex markers program lists one marker per vertex. -/
@[simp] theorem finiteNetworkFlagRawVertexMarkersProgram_run
    (input : FiniteNetworkFlagRawInput) :
    finiteNetworkFlagRawVertexMarkersProgram.run input =
      List.replicate input.1.vertexCount () := by
  rw [finiteNetworkFlagRawVertexMarkersProgram]
  rw [Program.comp_run, finiteNetworkFlagEraseFrameProgram_run]
  change List.replicate
    ((finiteNetworkShapeFieldProgram 6).run input.1).length () = _
  simp [finiteNetworkShapeFieldProgram_run,
    RawShapeCode.serialise, RawShapeCode.ofShapeCode]

/-- The physical occurrence index of every supplied tuple row. -/
noncomputable def finiteNetworkFlagRawOccurrencesProgram :
    Program FiniteNetworkFlagRawInput (List ℕ)
      Raw_finiteNetworkFlagRawCompactBLPPrefixProgram LN :=
  (mapFramedList (projectFirst N_finiteNetworkFlagRawCompactBLPPrefixProgram LN)).comp
    ((projectSecond (listBitEncoding U_finiteNetworkFlagRawCompactBLPPrefixProgram) LRow).comp
      (projectSecond ShapeCode.rawBackedBitEncoding Tail))

/-- The occurrences program lists the occurrence of each tuple. -/
@[simp] theorem finiteNetworkFlagRawOccurrencesProgram_run
    (input : FiniteNetworkFlagRawInput) :
    finiteNetworkFlagRawOccurrencesProgram.run input =
      input.2.2.map Prod.fst := by
  change input.2.2.map Prod.fst = input.2.2.map Prod.fst
  rfl

/-- The three already-framed portions of the compact BLP source. -/
noncomputable def finiteNetworkFlagRawCompactBLPPrefixProgram :
    Program FiniteNetworkFlagRawInput
      ((List Unit × List ℕ) × List Unit)
      Raw_finiteNetworkFlagRawCompactBLPPrefixProgram Prefix := by
  let tail : Program _ _ Raw_finiteNetworkFlagRawCompactBLPPrefixProgram Tail :=
    projectSecond ShapeCode.rawBackedBitEncoding Tail
  let labels : Program _ _ Raw_finiteNetworkFlagRawCompactBLPPrefixProgram (listBitEncoding U_finiteNetworkFlagRawCompactBLPPrefixProgram) :=
    (projectFirst (listBitEncoding U_finiteNetworkFlagRawCompactBLPPrefixProgram) LRow).comp tail
  exact (finiteNetworkFlagRawVertexMarkersProgram.fanout
      finiteNetworkFlagRawOccurrencesProgram).fanout labels

/-- The prefix program pairs the vertex markers with the occurrences. -/
@[simp] theorem finiteNetworkFlagRawCompactBLPPrefixProgram_run
    (input : FiniteNetworkFlagRawInput) :
    finiteNetworkFlagRawCompactBLPPrefixProgram.run input =
      ((List.replicate input.1.vertexCount (),
        input.2.2.map Prod.fst), input.2.1) := by
  simp [finiteNetworkFlagRawCompactBLPPrefixProgram]
  rfl

end SymPlGH.Bridge
