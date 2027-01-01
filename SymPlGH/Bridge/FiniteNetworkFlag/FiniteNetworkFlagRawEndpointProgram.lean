module

public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawTriangleCandidatesProgram
public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawRotationProgram
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.NaturalDivision
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Physical endpoints and ordered port indices of raw flag candidates

The following standard-TM2 clients read a candidate's wire end from
the canonical representative list, then locate that flag in its
vertex's ordered port row. Out-of-range requests use total defaults;
the checked raw decoder supplies the in-range hypotheses.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Diagram SymPlGH.Source
open SymPlGH.Complexity.Structured

abbrev N_finiteNetworkFlagRawEndpointProgram := natBitEncoding
abbrev B_finiteNetworkFlagRawEndpointProgram := boolBitEncoding
abbrev LN_finiteNetworkFlagRawEndpointProgram := listBitEncoding N_finiteNetworkFlagRawEndpointProgram
abbrev LLN_finiteNetworkFlagRawEndpointProgram := listBitEncoding LN_finiteNetworkFlagRawEndpointProgram
abbrev Raw_finiteNetworkFlagRawEndpointProgram := finiteNetworkFlagRawInputEncoding
abbrev Row_finiteNetworkFlagRawEndpointProgram := prodBitEncoding N_finiteNetworkFlagRawEndpointProgram LN_finiteNetworkFlagRawEndpointProgram
abbrev FiniteNetworkFlagRawEndpointProgram.LRow := listBitEncoding Row_finiteNetworkFlagRawEndpointProgram
open FiniteNetworkFlagRawEndpointProgram
abbrev FiniteNetworkFlagRawEndpointProgram.Tail := prodBitEncoding
  (listBitEncoding unitBitEncoding) LRow
abbrev FiniteNetworkFlagRawEndpointProgram.NB := prodBitEncoding N_finiteNetworkFlagRawEndpointProgram B_finiteNetworkFlagRawEndpointProgram
abbrev FiniteNetworkFlagRawEndpointProgram.NBB := prodBitEncoding NB B_finiteNetworkFlagRawEndpointProgram
abbrev FiniteNetworkFlagRawEndpointProgram.Candidate := prodBitEncoding NBB N_finiteNetworkFlagRawEndpointProgram
abbrev Input_finiteNetworkFlagRawEndpointProgram := prodBitEncoding Raw_finiteNetworkFlagRawEndpointProgram Candidate

/-- The raw end flag named by a candidate, with total defaults. -/
def finiteNetworkFlagRawEndFlag
    (input : FiniteNetworkFlagRawInput)
    (candidate : (((ℕ × Bool) × Bool) × ℕ)) : ℕ :=
  let representative :=
    (input.1.pairingWireList.map Fin.val)[candidate.1.1.1]?.getD 0
  if candidate.1.1.2 then
    (RawShapeCode.ofShapeCode input.1).pairing[representative]?.getD 0
  else representative

/-- Source-paid physical end-flag lookup. -/
noncomputable def finiteNetworkFlagRawEndFlagProgram :
    Program (FiniteNetworkFlagRawInput ×
      (((ℕ × Bool) × Bool) × ℕ)) ℕ Input_finiteNetworkFlagRawEndpointProgram N_finiteNetworkFlagRawEndpointProgram := by
  let source : Program _ _ Input_finiteNetworkFlagRawEndpointProgram Raw_finiteNetworkFlagRawEndpointProgram := projectFirst Raw_finiteNetworkFlagRawEndpointProgram Candidate
  let candidate : Program _ _ Input_finiteNetworkFlagRawEndpointProgram Candidate := projectSecond Raw_finiteNetworkFlagRawEndpointProgram Candidate
  let slot : Program _ _ Input_finiteNetworkFlagRawEndpointProgram NBB :=
    (projectFirst NBB N_finiteNetworkFlagRawEndpointProgram).comp candidate
  let wireEnd : Program _ _ Input_finiteNetworkFlagRawEndpointProgram NB :=
    (projectFirst NB B_finiteNetworkFlagRawEndpointProgram).comp slot
  let wireIndex : Program _ _ Input_finiteNetworkFlagRawEndpointProgram N_finiteNetworkFlagRawEndpointProgram :=
    (projectFirst N_finiteNetworkFlagRawEndpointProgram B_finiteNetworkFlagRawEndpointProgram).comp wireEnd
  let endSide : Program _ _ Input_finiteNetworkFlagRawEndpointProgram B_finiteNetworkFlagRawEndpointProgram :=
    (projectSecond N_finiteNetworkFlagRawEndpointProgram B_finiteNetworkFlagRawEndpointProgram).comp wireEnd
  let representatives : Program _ _ Input_finiteNetworkFlagRawEndpointProgram LN_finiteNetworkFlagRawEndpointProgram :=
    finiteNetworkFlagRawWireRepresentativesProgram.comp source
  let representative : Program _ _ Input_finiteNetworkFlagRawEndpointProgram N_finiteNetworkFlagRawEndpointProgram :=
    (selectFramedListGetD N_finiteNetworkFlagRawEndpointProgram 0).comp
      (wireIndex.fanout representatives)
  let shape : Program _ _ Input_finiteNetworkFlagRawEndpointProgram ShapeCode.rawBackedBitEncoding :=
    (projectFirst ShapeCode.rawBackedBitEncoding Tail).comp source
  let pairing : Program _ _ Input_finiteNetworkFlagRawEndpointProgram LN_finiteNetworkFlagRawEndpointProgram :=
    finiteNetworkShapePairingProgram.comp shape
  let partner : Program _ _ Input_finiteNetworkFlagRawEndpointProgram N_finiteNetworkFlagRawEndpointProgram :=
    (selectFramedListGetD N_finiteNetworkFlagRawEndpointProgram 0).comp
      (representative.fanout pairing)
  exact ((selectByBool N_finiteNetworkFlagRawEndpointProgram).comp
    (endSide.fanout (partner.fanout representative))).transport
      (fun input => finiteNetworkFlagRawEndFlag input.1 input.2)
      (by
        rintro ⟨raw, c⟩
        have hshape :
            ((projectFirst ShapeCode.rawBackedBitEncoding Tail).comp
              (projectFirst Raw_finiteNetworkFlagRawEndpointProgram Candidate)).run (raw, c) = raw.1 := rfl
        simp [finiteNetworkFlagRawEndFlag,
          source, candidate, slot, wireEnd, wireIndex, endSide,
          representatives, representative, shape, pairing, partner,
          hshape, RawShapeCode.ofShapeCode])

/-- The end-flag program computes the physical end flag of a raw flag candidate. -/
@[simp] theorem finiteNetworkFlagRawEndFlagProgram_run
    (input : FiniteNetworkFlagRawInput)
    (candidate : (((ℕ × Bool) × Bool) × ℕ)) :
    finiteNetworkFlagRawEndFlagProgram.run (input, candidate) =
      finiteNetworkFlagRawEndFlag input candidate := rfl

/-- Raw vertex attachment divided by two; checked closed inputs
have an even attachment at every physical wire end. -/
noncomputable def finiteNetworkFlagRawEndVertexProgram :
    Program (FiniteNetworkFlagRawInput ×
      (((ℕ × Bool) × Bool) × ℕ)) ℕ Input_finiteNetworkFlagRawEndpointProgram N_finiteNetworkFlagRawEndpointProgram := by
  let source : Program _ _ Input_finiteNetworkFlagRawEndpointProgram Raw_finiteNetworkFlagRawEndpointProgram := projectFirst Raw_finiteNetworkFlagRawEndpointProgram Candidate
  let shape : Program _ _ Input_finiteNetworkFlagRawEndpointProgram ShapeCode.rawBackedBitEncoding :=
    (projectFirst ShapeCode.rawBackedBitEncoding Tail).comp source
  let attachments : Program _ _ Input_finiteNetworkFlagRawEndpointProgram LN_finiteNetworkFlagRawEndpointProgram :=
    finiteNetworkShapeAttachmentProgram.comp shape
  let attached : Program _ _ Input_finiteNetworkFlagRawEndpointProgram N_finiteNetworkFlagRawEndpointProgram :=
    (selectFramedListGetD N_finiteNetworkFlagRawEndpointProgram 0).comp
      (finiteNetworkFlagRawEndFlagProgram.fanout attachments)
  exact divTwo.comp attached

/-- Find the end flag's ordered position in its physical vertex row. -/
noncomputable def finiteNetworkFlagRawEndPortProgram :
    Program (FiniteNetworkFlagRawInput ×
      (((ℕ × Bool) × Bool) × ℕ)) ℕ Input_finiteNetworkFlagRawEndpointProgram N_finiteNetworkFlagRawEndpointProgram := by
  let source : Program _ _ Input_finiteNetworkFlagRawEndpointProgram Raw_finiteNetworkFlagRawEndpointProgram := projectFirst Raw_finiteNetworkFlagRawEndpointProgram Candidate
  let shape : Program _ _ Input_finiteNetworkFlagRawEndpointProgram ShapeCode.rawBackedBitEncoding :=
    (projectFirst ShapeCode.rawBackedBitEncoding Tail).comp source
  let rawShape : Program _ _ Input_finiteNetworkFlagRawEndpointProgram RawShapeCode.bitEncoding :=
    finiteNetworkShapeToRawProgram.comp shape
  let portRows : Program _ _ Input_finiteNetworkFlagRawEndpointProgram LLN_finiteNetworkFlagRawEndpointProgram :=
    RawShapeCode.naturalPortRowsProgram.comp rawShape
  let vertexRow : Program _ _ Input_finiteNetworkFlagRawEndpointProgram LN_finiteNetworkFlagRawEndpointProgram :=
    (selectFramedListGetD LN_finiteNetworkFlagRawEndpointProgram []).comp
      (finiteNetworkFlagRawEndVertexProgram.fanout portRows)
  exact (firstIndexFramedList N_finiteNetworkFlagRawEndpointProgram).comp
    (finiteNetworkFlagRawEndFlagProgram.fanout vertexRow)

/-- The tuple row's label at the located endpoint port. -/
noncomputable def finiteNetworkFlagRawEndLabelProgram :
    Program (FiniteNetworkFlagRawInput ×
      (((ℕ × Bool) × Bool) × ℕ)) ℕ Input_finiteNetworkFlagRawEndpointProgram N_finiteNetworkFlagRawEndpointProgram := by
  let source : Program _ _ Input_finiteNetworkFlagRawEndpointProgram Raw_finiteNetworkFlagRawEndpointProgram := projectFirst Raw_finiteNetworkFlagRawEndpointProgram Candidate
  let candidate : Program _ _ Input_finiteNetworkFlagRawEndpointProgram Candidate := projectSecond Raw_finiteNetworkFlagRawEndpointProgram Candidate
  let tupleIndex : Program _ _ Input_finiteNetworkFlagRawEndpointProgram N_finiteNetworkFlagRawEndpointProgram :=
    (projectSecond NBB N_finiteNetworkFlagRawEndpointProgram).comp candidate
  let rawTail : Program _ _ Input_finiteNetworkFlagRawEndpointProgram Tail :=
    (projectSecond ShapeCode.rawBackedBitEncoding Tail).comp source
  let rows : Program _ _ Input_finiteNetworkFlagRawEndpointProgram LRow :=
    (projectSecond (listBitEncoding unitBitEncoding) LRow).comp rawTail
  let tupleRow : Program _ _ Input_finiteNetworkFlagRawEndpointProgram Row_finiteNetworkFlagRawEndpointProgram :=
    (selectFramedListGetD Row_finiteNetworkFlagRawEndpointProgram (0, [])).comp
      (tupleIndex.fanout rows)
  let labels : Program _ _ Input_finiteNetworkFlagRawEndpointProgram LN_finiteNetworkFlagRawEndpointProgram :=
    (projectSecond N_finiteNetworkFlagRawEndpointProgram LN_finiteNetworkFlagRawEndpointProgram).comp tupleRow
  exact (selectFramedListGetD N_finiteNetworkFlagRawEndpointProgram 0).comp
    (finiteNetworkFlagRawEndPortProgram.fanout labels)

end SymPlGH.Bridge
