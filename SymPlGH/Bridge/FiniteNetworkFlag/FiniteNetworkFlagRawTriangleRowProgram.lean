module

public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawTriangleIndicesProgram
public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawTriangleFilterProgram
public import SymPlGH.Core.Finite.FiniteNetworkPairComplex
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Source-paid dense flag-triangle rows

Each physical admissible candidate prints its three edge offsets,
tuple variable index, and alternating sign. Mapping the client over
the filtered candidate list preserves that list's dense order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured

abbrev N_finiteNetworkFlagRawTriangleRowProgram := natBitEncoding
abbrev B_finiteNetworkFlagRawTriangleRowProgram := boolBitEncoding
abbrev Raw_finiteNetworkFlagRawTriangleRowProgram := finiteNetworkFlagRawInputEncoding
abbrev FiniteNetworkFlagRawTriangleRowProgram.NB := prodBitEncoding N_finiteNetworkFlagRawTriangleRowProgram B_finiteNetworkFlagRawTriangleRowProgram
open FiniteNetworkFlagRawTriangleRowProgram
abbrev FiniteNetworkFlagRawTriangleRowProgram.NBB := prodBitEncoding NB B_finiteNetworkFlagRawTriangleRowProgram
abbrev FiniteNetworkFlagRawTriangleRowProgram.Candidate := prodBitEncoding NBB N_finiteNetworkFlagRawTriangleRowProgram
abbrev Input_finiteNetworkFlagRawTriangleRowProgram := prodBitEncoding Raw_finiteNetworkFlagRawTriangleRowProgram Candidate
abbrev FiniteNetworkFlagRawTriangleRowProgram.ThreeEdges := prodBitEncoding (prodBitEncoding N_finiteNetworkFlagRawTriangleRowProgram N_finiteNetworkFlagRawTriangleRowProgram) N_finiteNetworkFlagRawTriangleRowProgram
abbrev Annotation_finiteNetworkFlagRawTriangleRowProgram := prodBitEncoding N_finiteNetworkFlagRawTriangleRowProgram ratBitEncoding
abbrev Row_finiteNetworkFlagRawTriangleRowProgram := prodBitEncoding ThreeEdges Annotation_finiteNetworkFlagRawTriangleRowProgram

/-- The fixed two-bit sign table as a standard-TM2 program. -/
noncomputable def finiteNetworkFlagRawSignProgram :
    Program (Bool × Bool) ℚ
      (prodBitEncoding B_finiteNetworkFlagRawTriangleRowProgram B_finiteNetworkFlagRawTriangleRowProgram) ratBitEncoding :=
  ofFiniteDomain (prodBitEncoding B_finiteNetworkFlagRawTriangleRowProgram B_finiteNetworkFlagRawTriangleRowProgram) ratBitEncoding
    (fun sides => finiteNetworkFlagSign sides.1 sides.2)

/-- The sign program computes the sign of an end side and a face side. -/
@[simp] theorem finiteNetworkFlagRawSignProgram_run
    (endSide faceSide : Bool) :
    finiteNetworkFlagRawSignProgram.run
      (endSide, faceSide) =
        finiteNetworkFlagSign endSide faceSide := rfl

/-- One physical row of the triangle packet. -/
noncomputable def finiteNetworkFlagRawTriangleRowProgram :
    Program (FiniteNetworkFlagRawInput ×
      (((ℕ × Bool) × Bool) × ℕ))
      (((ℕ × ℕ) × ℕ) × (ℕ × ℚ))
      Input_finiteNetworkFlagRawTriangleRowProgram Row_finiteNetworkFlagRawTriangleRowProgram := by
  let candidate : Program _ _ Input_finiteNetworkFlagRawTriangleRowProgram Candidate := projectSecond Raw_finiteNetworkFlagRawTriangleRowProgram Candidate
  let slot : Program _ _ Input_finiteNetworkFlagRawTriangleRowProgram NBB :=
    (projectFirst NBB N_finiteNetworkFlagRawTriangleRowProgram).comp candidate
  let wireEnd : Program _ _ Input_finiteNetworkFlagRawTriangleRowProgram NB :=
    (projectFirst NB B_finiteNetworkFlagRawTriangleRowProgram).comp slot
  let endSide : Program _ _ Input_finiteNetworkFlagRawTriangleRowProgram B_finiteNetworkFlagRawTriangleRowProgram :=
    (projectSecond N_finiteNetworkFlagRawTriangleRowProgram B_finiteNetworkFlagRawTriangleRowProgram).comp wireEnd
  let faceSide : Program _ _ Input_finiteNetworkFlagRawTriangleRowProgram B_finiteNetworkFlagRawTriangleRowProgram :=
    (projectSecond NB B_finiteNetworkFlagRawTriangleRowProgram).comp slot
  let tuple : Program _ _ Input_finiteNetworkFlagRawTriangleRowProgram N_finiteNetworkFlagRawTriangleRowProgram :=
    (projectSecond NBB N_finiteNetworkFlagRawTriangleRowProgram).comp candidate
  let sign : Program _ _ Input_finiteNetworkFlagRawTriangleRowProgram ratBitEncoding :=
    finiteNetworkFlagRawSignProgram.comp (endSide.fanout faceSide)
  exact finiteNetworkFlagRawTriangleEdgeIndicesProgram.fanout
    (tuple.fanout sign)

/-- The triangle row program computes the row of a candidate. -/
theorem finiteNetworkFlagRawTriangleRowProgram_run
    (input : FiniteNetworkFlagRawInput)
    (candidate : (((ℕ × Bool) × Bool) × ℕ)) :
    finiteNetworkFlagRawTriangleRowProgram.run
      (input, candidate) =
        (finiteNetworkFlagRawTriangleEdgeIndices input candidate,
          (candidate.2,
            finiteNetworkFlagSign candidate.1.1.2 candidate.1.2)) := by
  simp [finiteNetworkFlagRawTriangleRowProgram,
    finiteNetworkFlagRawTriangleEdgeIndicesProgram_run]

/-- All admissible triangle rows in the source's dense filtered order. -/
noncomputable def finiteNetworkFlagRawDenseTriangleRowsProgram :
    Program FiniteNetworkFlagRawInput
      (List (((ℕ × ℕ) × ℕ) × (ℕ × ℚ)))
      Raw_finiteNetworkFlagRawTriangleRowProgram (listBitEncoding Row_finiteNetworkFlagRawTriangleRowProgram) :=
  (retainedWordRow finiteNetworkFlagRawTriangleRowProgram).comp
    ((Program.identity Raw_finiteNetworkFlagRawTriangleRowProgram).fanout
      finiteNetworkFlagRawDenseTrianglesProgram)

/-- The dense triangle rows program computes the rows of the allowed candidates. -/
@[simp] theorem finiteNetworkFlagRawDenseTriangleRowsProgram_run
    (input : FiniteNetworkFlagRawInput) :
    finiteNetworkFlagRawDenseTriangleRowsProgram.run input =
      (finiteNetworkFlagRawDenseTrianglesProgram.run input).map
        (fun candidate =>
          (finiteNetworkFlagRawTriangleEdgeIndices input candidate,
            (candidate.2,
              finiteNetworkFlagSign
                candidate.1.1.2 candidate.1.2))) := by
  simp [finiteNetworkFlagRawDenseTriangleRowsProgram,
    finiteNetworkFlagRawTriangleRowProgram_run]

end SymPlGH.Bridge
