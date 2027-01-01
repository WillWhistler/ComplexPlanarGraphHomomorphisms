module

public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawTriangleCandidatesProgram
public import SymPlGH.Complexity.Structured.RetainedFramedFilter
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.Natural

/-!
# Source-paid admissible physical flag triangles

Each padded slot-tuple candidate is retained precisely when the
physical tuple row's occurrence matches the attachment vertex of its
wire end. The source word, pairing table, attachment table, tuple
rows and filtered candidate list all remain framed machine inputs.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Diagram
open SymPlGH.Complexity.Structured

abbrev N_finiteNetworkFlagRawTriangleFilterProgram := natBitEncoding
abbrev B_finiteNetworkFlagRawTriangleFilterProgram := boolBitEncoding
abbrev FiniteNetworkFlagRawTriangleFilterProgram.LN := listBitEncoding N_finiteNetworkFlagRawTriangleFilterProgram
open FiniteNetworkFlagRawTriangleFilterProgram
abbrev Raw_finiteNetworkFlagRawTriangleFilterProgram := finiteNetworkFlagRawInputEncoding
abbrev Row_finiteNetworkFlagRawTriangleFilterProgram := prodBitEncoding N_finiteNetworkFlagRawTriangleFilterProgram LN
abbrev FiniteNetworkFlagRawTriangleFilterProgram.LRow := listBitEncoding Row_finiteNetworkFlagRawTriangleFilterProgram
abbrev FiniteNetworkFlagRawTriangleFilterProgram.Tail := prodBitEncoding
  (listBitEncoding unitBitEncoding) LRow
abbrev FiniteNetworkFlagRawTriangleFilterProgram.NB := prodBitEncoding N_finiteNetworkFlagRawTriangleFilterProgram B_finiteNetworkFlagRawTriangleFilterProgram
abbrev FiniteNetworkFlagRawTriangleFilterProgram.NBB := prodBitEncoding NB B_finiteNetworkFlagRawTriangleFilterProgram
abbrev FiniteNetworkFlagRawTriangleFilterProgram.Candidate := prodBitEncoding NBB N_finiteNetworkFlagRawTriangleFilterProgram
abbrev Input_finiteNetworkFlagRawTriangleFilterProgram := prodBitEncoding Raw_finiteNetworkFlagRawTriangleFilterProgram Candidate

/-- Concrete row-and-table test for one padded physical candidate.
All optional reads are total; checked inputs use only in-range slots. -/
def finiteNetworkFlagRawTriangleAllowed
    (input : FiniteNetworkFlagRawInput)
    (candidate : (((ℕ × Bool) × Bool) × ℕ)) : Bool :=
  let representatives := input.1.pairingWireList.map Fin.val
  let representative := representatives[candidate.1.1.1]?.getD 0
  let pairing := (RawShapeCode.ofShapeCode input.1).pairing
  let endFlag := if candidate.1.1.2 then
      pairing[representative]?.getD 0 else representative
  let attachment := (RawShapeCode.ofShapeCode input.1).attach
  let occurrence := (input.2.2[candidate.2]?.getD (0, [])).1
  decide (occurrence + occurrence = attachment[endFlag]?.getD 0)

/-- A standard-TM2 client for the occurrence/attachment test. -/
noncomputable def finiteNetworkFlagRawTriangleAllowedProgram :
    Program (FiniteNetworkFlagRawInput ×
      (((ℕ × Bool) × Bool) × ℕ)) Bool Input_finiteNetworkFlagRawTriangleFilterProgram B_finiteNetworkFlagRawTriangleFilterProgram := by
  let source : Program _ _ Input_finiteNetworkFlagRawTriangleFilterProgram Raw_finiteNetworkFlagRawTriangleFilterProgram := projectFirst Raw_finiteNetworkFlagRawTriangleFilterProgram Candidate
  let candidate : Program _ _ Input_finiteNetworkFlagRawTriangleFilterProgram Candidate := projectSecond Raw_finiteNetworkFlagRawTriangleFilterProgram Candidate
  let slot : Program _ _ Input_finiteNetworkFlagRawTriangleFilterProgram NBB :=
    (projectFirst NBB N_finiteNetworkFlagRawTriangleFilterProgram).comp candidate
  let wireEnd : Program _ _ Input_finiteNetworkFlagRawTriangleFilterProgram NB :=
    (projectFirst NB B_finiteNetworkFlagRawTriangleFilterProgram).comp slot
  let wireIndex : Program _ _ Input_finiteNetworkFlagRawTriangleFilterProgram N_finiteNetworkFlagRawTriangleFilterProgram :=
    (projectFirst N_finiteNetworkFlagRawTriangleFilterProgram B_finiteNetworkFlagRawTriangleFilterProgram).comp wireEnd
  let endSide : Program _ _ Input_finiteNetworkFlagRawTriangleFilterProgram B_finiteNetworkFlagRawTriangleFilterProgram :=
    (projectSecond N_finiteNetworkFlagRawTriangleFilterProgram B_finiteNetworkFlagRawTriangleFilterProgram).comp wireEnd
  let tupleIndex : Program _ _ Input_finiteNetworkFlagRawTriangleFilterProgram N_finiteNetworkFlagRawTriangleFilterProgram :=
    (projectSecond NBB N_finiteNetworkFlagRawTriangleFilterProgram).comp candidate
  let representatives : Program _ _ Input_finiteNetworkFlagRawTriangleFilterProgram LN :=
    finiteNetworkFlagRawWireRepresentativesProgram.comp source
  let representative : Program _ _ Input_finiteNetworkFlagRawTriangleFilterProgram N_finiteNetworkFlagRawTriangleFilterProgram :=
    (selectFramedListGetD N_finiteNetworkFlagRawTriangleFilterProgram 0).comp
      (wireIndex.fanout representatives)
  let shape : Program _ _ Input_finiteNetworkFlagRawTriangleFilterProgram ShapeCode.rawBackedBitEncoding :=
    (projectFirst ShapeCode.rawBackedBitEncoding Tail).comp source
  let pairing : Program _ _ Input_finiteNetworkFlagRawTriangleFilterProgram LN :=
    finiteNetworkShapePairingProgram.comp shape
  let partner : Program _ _ Input_finiteNetworkFlagRawTriangleFilterProgram N_finiteNetworkFlagRawTriangleFilterProgram :=
    (selectFramedListGetD N_finiteNetworkFlagRawTriangleFilterProgram 0).comp
      (representative.fanout pairing)
  let endFlag : Program _ _ Input_finiteNetworkFlagRawTriangleFilterProgram N_finiteNetworkFlagRawTriangleFilterProgram :=
    (selectByBool N_finiteNetworkFlagRawTriangleFilterProgram).comp
      (endSide.fanout (partner.fanout representative))
  let attachment : Program _ _ Input_finiteNetworkFlagRawTriangleFilterProgram LN :=
    finiteNetworkShapeAttachmentProgram.comp shape
  let endAttachment : Program _ _ Input_finiteNetworkFlagRawTriangleFilterProgram N_finiteNetworkFlagRawTriangleFilterProgram :=
    (selectFramedListGetD N_finiteNetworkFlagRawTriangleFilterProgram 0).comp
      (endFlag.fanout attachment)
  let rawTail : Program _ _ Input_finiteNetworkFlagRawTriangleFilterProgram Tail :=
    (projectSecond ShapeCode.rawBackedBitEncoding Tail).comp source
  let rows : Program _ _ Input_finiteNetworkFlagRawTriangleFilterProgram LRow :=
    (projectSecond (listBitEncoding unitBitEncoding) LRow).comp rawTail
  let tupleRow : Program _ _ Input_finiteNetworkFlagRawTriangleFilterProgram Row_finiteNetworkFlagRawTriangleFilterProgram :=
    (selectFramedListGetD Row_finiteNetworkFlagRawTriangleFilterProgram (0, [])).comp
      (tupleIndex.fanout rows)
  let occurrence : Program _ _ Input_finiteNetworkFlagRawTriangleFilterProgram N_finiteNetworkFlagRawTriangleFilterProgram :=
    (projectFirst N_finiteNetworkFlagRawTriangleFilterProgram LN).comp tupleRow
  let twiceOccurrence : Program _ _ Input_finiteNetworkFlagRawTriangleFilterProgram N_finiteNetworkFlagRawTriangleFilterProgram :=
    add.comp (occurrence.fanout occurrence)
  exact (equal.comp (twiceOccurrence.fanout endAttachment)).transport
    (fun input => finiteNetworkFlagRawTriangleAllowed input.1 input.2)
    (fun input => by
      rcases input with ⟨raw, c⟩
      have hshape :
          ((projectFirst ShapeCode.rawBackedBitEncoding Tail).comp
            (projectFirst Raw_finiteNetworkFlagRawTriangleFilterProgram Candidate)).run (raw, c) = raw.1 := rfl
      have htail :
          ((projectSecond ShapeCode.rawBackedBitEncoding Tail).comp
            (projectFirst Raw_finiteNetworkFlagRawTriangleFilterProgram Candidate)).run (raw, c) = raw.2 := rfl
      simp [finiteNetworkFlagRawTriangleAllowed,
        source, candidate, slot, wireEnd, wireIndex, endSide,
        tupleIndex, representatives, representative, shape,
        pairing, partner, endFlag, attachment, endAttachment,
        rawTail, rows, tupleRow, occurrence, twiceOccurrence,
        RawShapeCode.ofShapeCode, Program.comp_run,
        projectFirst_run, projectSecond_run, hshape, htail])

/-- The triangle filter tests whether a candidate triangle is allowed. -/
@[simp] theorem finiteNetworkFlagRawTriangleAllowedProgram_run
    (input : FiniteNetworkFlagRawInput)
    (candidate : (((ℕ × Bool) × Bool) × ℕ)) :
    finiteNetworkFlagRawTriangleAllowedProgram.run
      (input, candidate) =
      finiteNetworkFlagRawTriangleAllowed input candidate := rfl

/-- Dense physical triangle candidates, with the source paying for
every padded position and every admissibility check. -/
noncomputable def finiteNetworkFlagRawDenseTrianglesProgram :
    Program FiniteNetworkFlagRawInput
      (List (((ℕ × Bool) × Bool) × ℕ))
      Raw_finiteNetworkFlagRawTriangleFilterProgram (listBitEncoding Candidate) :=
  retainedFramedFilter Raw_finiteNetworkFlagRawTriangleFilterProgram Candidate
    finiteNetworkFlagRawTriangleCandidatesProgram
    finiteNetworkFlagRawTriangleAllowedProgram

end SymPlGH.Bridge
