module

public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawWireIndexProgram
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListCartesian

/-!
# Source-paid padded physical flag slots

The source's canonical wire-representative word and tuple-row word
pay for the padded `(wire, end, face side, tuple)` box. The Boolean
side lists are constant size. Admissibility is filtered in a later
program.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured
open SymPlGH.Diagram

abbrev N_finiteNetworkFlagRawTriangleCandidatesProgram := natBitEncoding
abbrev B_finiteNetworkFlagRawTriangleCandidatesProgram := boolBitEncoding
abbrev FiniteNetworkFlagRawTriangleCandidatesProgram.LN := listBitEncoding N_finiteNetworkFlagRawTriangleCandidatesProgram
open FiniteNetworkFlagRawTriangleCandidatesProgram
abbrev FiniteNetworkFlagRawTriangleCandidatesProgram.LB := listBitEncoding B_finiteNetworkFlagRawTriangleCandidatesProgram
abbrev Raw_finiteNetworkFlagRawTriangleCandidatesProgram := finiteNetworkFlagRawInputEncoding
abbrev Row_finiteNetworkFlagRawTriangleCandidatesProgram := prodBitEncoding N_finiteNetworkFlagRawTriangleCandidatesProgram LN
abbrev FiniteNetworkFlagRawTriangleCandidatesProgram.LRow := listBitEncoding Row_finiteNetworkFlagRawTriangleCandidatesProgram
abbrev FiniteNetworkFlagRawTriangleCandidatesProgram.NB := prodBitEncoding N_finiteNetworkFlagRawTriangleCandidatesProgram B_finiteNetworkFlagRawTriangleCandidatesProgram
abbrev FiniteNetworkFlagRawTriangleCandidatesProgram.NBB := prodBitEncoding NB B_finiteNetworkFlagRawTriangleCandidatesProgram
abbrev FiniteNetworkFlagRawTriangleCandidatesProgram.Candidate := prodBitEncoding NBB N_finiteNetworkFlagRawTriangleCandidatesProgram

/-- Binary zero-based positions of an actually framed source list. -/
noncomputable def finiteNetworkBinaryFrameIndices
    {α : Type} (encoding : BitEncoding α) :
    Program (List α) (List ℕ)
      (listBitEncoding encoding) LN :=
  (mapFramedList (projectFirst N_finiteNetworkFlagRawTriangleCandidatesProgram encoding)).comp
    (enumerateFramedList encoding)

/-- The frame indices program lists the indices of the entries. -/
@[simp] theorem finiteNetworkBinaryFrameIndices_run
    {α : Type} (encoding : BitEncoding α) (entries : List α) :
    (finiteNetworkBinaryFrameIndices encoding).run entries =
      List.range entries.length := by
  simp [finiteNetworkBinaryFrameIndices,
    List.mapIdx_eq_ofFn, List.ofFn_eq_map,
    List.map_coe_finRange_eq_range, Function.comp_def]

/-- Canonical wire indices, paid by the physical wire-representative
list computed from the shape's raw pairing table. -/
noncomputable def finiteNetworkFlagRawWireIndicesProgram :
    Program FiniteNetworkFlagRawInput (List ℕ)
      Raw_finiteNetworkFlagRawTriangleCandidatesProgram LN :=
  (finiteNetworkBinaryFrameIndices N_finiteNetworkFlagRawTriangleCandidatesProgram).comp
    finiteNetworkFlagRawWireRepresentativesProgram

/-- The wire indices program lists the wire indices. -/
@[simp] theorem finiteNetworkFlagRawWireIndicesProgram_run
    (input : FiniteNetworkFlagRawInput) :
    finiteNetworkFlagRawWireIndicesProgram.run input =
      List.range input.1.pairingWireList.length := by
  simp [finiteNetworkFlagRawWireIndicesProgram]

/-- The zero-based tuple indices paid by actual tuple rows. -/
noncomputable def finiteNetworkFlagRawTupleIndicesProgram :
    Program FiniteNetworkFlagRawInput (List ℕ)
      Raw_finiteNetworkFlagRawTriangleCandidatesProgram LN :=
  (finiteNetworkBinaryFrameIndices Row_finiteNetworkFlagRawTriangleCandidatesProgram).comp
    ((projectSecond (listBitEncoding unitBitEncoding) LRow).comp
      (projectSecond ShapeCode.rawBackedBitEncoding
        (prodBitEncoding (listBitEncoding unitBitEncoding) LRow)))

/-- The tuple indices program lists the indices of the tuples. -/
@[simp] theorem finiteNetworkFlagRawTupleIndicesProgram_run
    (input : FiniteNetworkFlagRawInput) :
    finiteNetworkFlagRawTupleIndicesProgram.run input =
      List.range input.2.2.length := by
  simp only [finiteNetworkFlagRawTupleIndicesProgram,
    Program.comp_run, finiteNetworkBinaryFrameIndices_run]
  rfl

/-- The two fixed side flags in physical binary-digit order. -/
noncomputable def finiteNetworkFlagRawSideProgram :
    Program FiniteNetworkFlagRawInput (List Bool) Raw_finiteNetworkFlagRawTriangleCandidatesProgram LB :=
  constant Raw_finiteNetworkFlagRawTriangleCandidatesProgram LB [false, true]

/-- All wire-end pairs in wire-major physical order. -/
noncomputable def finiteNetworkFlagRawWireEndsProgram :
    Program FiniteNetworkFlagRawInput (List (ℕ × Bool))
      Raw_finiteNetworkFlagRawTriangleCandidatesProgram (listBitEncoding NB) :=
  (cartesianFramedList N_finiteNetworkFlagRawTriangleCandidatesProgram B_finiteNetworkFlagRawTriangleCandidatesProgram).comp
    (finiteNetworkFlagRawWireIndicesProgram.fanout
      finiteNetworkFlagRawSideProgram)

/-- All wire-end-face slots in physical order. -/
noncomputable def finiteNetworkFlagRawSlotsProgram :
    Program FiniteNetworkFlagRawInput (List ((ℕ × Bool) × Bool))
      Raw_finiteNetworkFlagRawTriangleCandidatesProgram (listBitEncoding NBB) :=
  (cartesianFramedList NB B_finiteNetworkFlagRawTriangleCandidatesProgram).comp
    (finiteNetworkFlagRawWireEndsProgram.fanout
      finiteNetworkFlagRawSideProgram)

/-- The full padded physical slot-tuple grid. -/
noncomputable def finiteNetworkFlagRawTriangleCandidatesProgram :
    Program FiniteNetworkFlagRawInput
      (List (((ℕ × Bool) × Bool) × ℕ))
      Raw_finiteNetworkFlagRawTriangleCandidatesProgram (listBitEncoding Candidate) :=
  (cartesianFramedList NBB N_finiteNetworkFlagRawTriangleCandidatesProgram).comp
    (finiteNetworkFlagRawSlotsProgram.fanout
      finiteNetworkFlagRawTupleIndicesProgram)

end SymPlGH.Bridge
