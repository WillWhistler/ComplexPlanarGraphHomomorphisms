module

public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawEndpointProgram
public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawRotationProgram
public import SymPlGH.Complexity.Structured.Finite
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Source-paid physical face-corner coordinate

A flag slot follows its current end when the end and face side bits
agree. Otherwise its corner is named by the inverse vertex rotation
of that end flag. The inverse lookup is paid by the raw rotation table.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Diagram SymPlGH.Source
open SymPlGH.Complexity.Structured

abbrev N_finiteNetworkFlagRawCornerProgram := natBitEncoding
abbrev B_finiteNetworkFlagRawCornerProgram := boolBitEncoding
abbrev LN_finiteNetworkFlagRawCornerProgram := listBitEncoding N_finiteNetworkFlagRawCornerProgram
abbrev Raw_finiteNetworkFlagRawCornerProgram := finiteNetworkFlagRawInputEncoding
abbrev FiniteNetworkFlagRawCornerProgram.Tail := prodBitEncoding
  (listBitEncoding unitBitEncoding)
    (listBitEncoding (prodBitEncoding N_finiteNetworkFlagRawCornerProgram LN_finiteNetworkFlagRawCornerProgram))
open FiniteNetworkFlagRawCornerProgram
abbrev FiniteNetworkFlagRawCornerProgram.NB := prodBitEncoding N_finiteNetworkFlagRawCornerProgram B_finiteNetworkFlagRawCornerProgram
abbrev FiniteNetworkFlagRawCornerProgram.NBB := prodBitEncoding NB B_finiteNetworkFlagRawCornerProgram
abbrev FiniteNetworkFlagRawCornerProgram.Candidate := prodBitEncoding NBB N_finiteNetworkFlagRawCornerProgram
abbrev Input_finiteNetworkFlagRawCornerProgram := prodBitEncoding Raw_finiteNetworkFlagRawCornerProgram Candidate

/-- Boolean equality of the two fixed-size side bits. -/
noncomputable def finiteNetworkFlagSameSideProgram :
    Program (Bool × Bool) Bool
      (prodBitEncoding B_finiteNetworkFlagRawCornerProgram B_finiteNetworkFlagRawCornerProgram) B_finiteNetworkFlagRawCornerProgram :=
  ofFiniteDomain (prodBitEncoding B_finiteNetworkFlagRawCornerProgram B_finiteNetworkFlagRawCornerProgram) B_finiteNetworkFlagRawCornerProgram
    (fun side => decide (side.1 = side.2))

/-- The same-side test compares two sides. -/
@[simp] theorem finiteNetworkFlagSameSideProgram_run
    (endSide faceSide : Bool) :
    finiteNetworkFlagSameSideProgram.run (endSide, faceSide) =
      decide (endSide = faceSide) := rfl

/-- Source-paid corner coordinate for one physical candidate. -/
noncomputable def finiteNetworkFlagRawCornerProgram :
    Program (FiniteNetworkFlagRawInput ×
      (((ℕ × Bool) × Bool) × ℕ)) ℕ Input_finiteNetworkFlagRawCornerProgram N_finiteNetworkFlagRawCornerProgram := by
  let source : Program _ _ Input_finiteNetworkFlagRawCornerProgram Raw_finiteNetworkFlagRawCornerProgram := projectFirst Raw_finiteNetworkFlagRawCornerProgram Candidate
  let candidate : Program _ _ Input_finiteNetworkFlagRawCornerProgram Candidate := projectSecond Raw_finiteNetworkFlagRawCornerProgram Candidate
  let slot : Program _ _ Input_finiteNetworkFlagRawCornerProgram NBB :=
    (projectFirst NBB N_finiteNetworkFlagRawCornerProgram).comp candidate
  let wireEnd : Program _ _ Input_finiteNetworkFlagRawCornerProgram NB :=
    (projectFirst NB B_finiteNetworkFlagRawCornerProgram).comp slot
  let endSide : Program _ _ Input_finiteNetworkFlagRawCornerProgram B_finiteNetworkFlagRawCornerProgram :=
    (projectSecond N_finiteNetworkFlagRawCornerProgram B_finiteNetworkFlagRawCornerProgram).comp wireEnd
  let faceSide : Program _ _ Input_finiteNetworkFlagRawCornerProgram B_finiteNetworkFlagRawCornerProgram :=
    (projectSecond NB B_finiteNetworkFlagRawCornerProgram).comp slot
  let sameSide : Program _ _ Input_finiteNetworkFlagRawCornerProgram B_finiteNetworkFlagRawCornerProgram :=
    finiteNetworkFlagSameSideProgram.comp
      (endSide.fanout faceSide)
  let shape : Program _ _ Input_finiteNetworkFlagRawCornerProgram ShapeCode.rawBackedBitEncoding :=
    (projectFirst ShapeCode.rawBackedBitEncoding Tail).comp source
  let inverse : Program _ _ Input_finiteNetworkFlagRawCornerProgram N_finiteNetworkFlagRawCornerProgram :=
    finiteNetworkShapeInverseRotationAtProgram.comp
      (shape.fanout finiteNetworkFlagRawEndFlagProgram)
  exact (selectByBool N_finiteNetworkFlagRawCornerProgram).comp
    (sameSide.fanout
      (finiteNetworkFlagRawEndFlagProgram.fanout inverse))

end SymPlGH.Bridge
