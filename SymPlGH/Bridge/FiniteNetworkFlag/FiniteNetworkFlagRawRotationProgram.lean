module

public import SymPlGH.Bridge.FiniteNetworkFlag.FiniteNetworkFlagRawShapeFieldsProgram
public import SymPlGH.Source.RawShapeCanonicalRotationTableProgram
public import SymPlGH.Complexity.Structured.FramedListFirstIndex

/-!
# Source-paid closed-shape rotation and inverse lookup

The raw-backed shape word is byte-for-byte its raw table encoding.
The physical rotation-table machine therefore applies
without recomputation. A framed first-occurrence scan gives the
inverse rotation coordinate used by a flag corner.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Diagram SymPlGH.Source
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_finiteNetworkFlagRawRotationProgram := natBitEncoding
abbrev LN_finiteNetworkFlagRawRotationProgram := listBitEncoding N_finiteNetworkFlagRawRotationProgram

/-- Reinterpret the same physical shape bits as the proof-free raw
table record consumed by the rotation machine. -/
noncomputable def finiteNetworkShapeToRawProgram :
    Program ShapeCode RawShapeCode
      ShapeCode.rawBackedBitEncoding RawShapeCode.bitEncoding where
  run := RawShapeCode.ofShapeCode
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := RawShapeCode.ofShapeCode)
      (function := RawShapeCode.ofShapeCode)
      (raw := (Program.identity RawShapeCode.bitEncoding).outputSize)
    · intro code
      rfl
    · intro code
      rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := RawShapeCode.ofShapeCode)
      (function := RawShapeCode.ofShapeCode)
      (raw := (Program.identity RawShapeCode.bitEncoding).polytime)
    · intro code
      rfl
    · intro code
      rfl

/-- The shape-to-raw program converts a shape code to a raw shape code. -/
@[simp] theorem finiteNetworkShapeToRawProgram_run
    (code : ShapeCode) :
    finiteNetworkShapeToRawProgram.run code =
      RawShapeCode.ofShapeCode code := rfl

/-- The complete canonical predecessor rotation as a framed
physical flag-index table. -/
noncomputable def finiteNetworkShapeRotationTableProgram :
    Program ShapeCode (List ℕ)
      ShapeCode.rawBackedBitEncoding LN_finiteNetworkFlagRawRotationProgram :=
  rawClosedRotationTableProgram.comp finiteNetworkShapeToRawProgram

/-- The rotation table program computes the rotation table of a shape code. -/
@[simp] theorem finiteNetworkShapeRotationTableProgram_run
    (code : ShapeCode) :
    finiteNetworkShapeRotationTableProgram.run code =
      rawClosedRotationTable (RawShapeCode.ofShapeCode code) := by
  simp [finiteNetworkShapeRotationTableProgram]

/-- Scan the printed rotation table for the unique predecessor of
one physical flag. An out-of-range request returns the table length. -/
noncomputable def finiteNetworkShapeInverseRotationAtProgram :
    Program (ShapeCode × ℕ) ℕ
      (prodBitEncoding ShapeCode.rawBackedBitEncoding N_finiteNetworkFlagRawRotationProgram) N_finiteNetworkFlagRawRotationProgram := by
  let shape : Program _ _ _ ShapeCode.rawBackedBitEncoding :=
    projectFirst ShapeCode.rawBackedBitEncoding N_finiteNetworkFlagRawRotationProgram
  let flag : Program _ _ _ N_finiteNetworkFlagRawRotationProgram :=
    projectSecond ShapeCode.rawBackedBitEncoding N_finiteNetworkFlagRawRotationProgram
  let rotation : Program _ _ _ LN_finiteNetworkFlagRawRotationProgram :=
    finiteNetworkShapeRotationTableProgram.comp shape
  exact (firstIndexFramedList N_finiteNetworkFlagRawRotationProgram).comp (flag.fanout rotation)

/-- The inverse rotation program computes the inverse rotation at a flag. -/
@[simp] theorem finiteNetworkShapeInverseRotationAtProgram_run
    (code : ShapeCode) (flag : ℕ) :
    finiteNetworkShapeInverseRotationAtProgram.run (code, flag) =
      (rawClosedRotationTable (RawShapeCode.ofShapeCode code)).idxOf
        flag := by
  simp [finiteNetworkShapeInverseRotationAtProgram]

end SymPlGH.Bridge
