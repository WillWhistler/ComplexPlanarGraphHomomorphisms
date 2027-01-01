module

public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZDoublePolygonOrderedCode
public import SymPlGH.Bridge.BooleanCSPCaiFuXZZ.BooleanCSPCaiFuXZZCapNumericProgram
public import SymPlGH.Complexity.Structured.PermutationTableWordProgram
public import SymPlGH.Complexity.Structured.FramedListGather
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.UnaryArithmetic
public import SymPlGH.Complexity.Structured.Conditional

/-! A total source-paid numeric doubled-polygon host printer. The input
is the paid list of source dart-rotation successors, in numeric dart
order. The exact semantic table has length twice the source edge count. -/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom
open PlanarHom.Complexity
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_booleanCSPCaiFuXZZDoublePolygonNumericProgram := SymPlGH.natBitEncoding
abbrev BooleanCSPCaiFuXZZDoublePolygonNumericProgram.NL := SymPlGH.listBitEncoding N_booleanCSPCaiFuXZZDoublePolygonNumericProgram
open BooleanCSPCaiFuXZZDoublePolygonNumericProgram
abbrev BooleanCSPCaiFuXZZDoublePolygonNumericProgram.NN := SymPlGH.prodBitEncoding N_booleanCSPCaiFuXZZDoublePolygonNumericProgram N_booleanCSPCaiFuXZZDoublePolygonNumericProgram
abbrev NNL := SymPlGH.listBitEncoding NN
abbrev U_booleanCSPCaiFuXZZDoublePolygonNumericProgram := SymPlGH.unaryNatBitEncoding

/-- The base source-dart slot underlying a polygon vertex slot. -/
def xzzPolygonSourceDartSlot (vertex : ℕ) : ℕ :=
  2 * ((vertex / 2) / 2) + vertex % 2

/-- For local slots 0 and 3 the side advances to the next source
dart, while slots 1 and 2 close the local pair. -/
def xzzPolygonUsesRotation (vertex : ℕ) : Bool :=
  decide (vertex % 2 = (vertex / 2) % 2)

/-- Total numeric endpoint of one polygon-side row. -/
def xzzPolygonSideTarget (rotation : List ℕ) (vertex : ℕ) : ℕ :=
  let source := xzzPolygonSourceDartSlot vertex
  if xzzPolygonUsesRotation vertex then
    xzzCopyZeroAddress (rotation[source]?.getD 0)
  else xzzCopyOneAddress source

/-- Total explicit host code. A well-formed source supplies a list of
length exactly twice its edge count; malformed tables remain total. -/
def xzzDoublePolygonNumericCode (rotation : List ℕ) : GraphCode where
  vertices := 2 * rotation.length
  edges :=
    (List.range rotation.length).map
      (fun dart => (2 * dart + 1, 2 * dart)) ++
    (List.range (2 * rotation.length)).map
      (fun vertex => (vertex, xzzPolygonSideTarget rotation vertex))

/-- The double polygon numeric code has `2 * rotation.length` vertices. -/
@[simp] theorem xzzDoublePolygonNumericCode_vertices
    (rotation : List ℕ) :
    (xzzDoublePolygonNumericCode rotation).vertices =
      2 * rotation.length := rfl

/-- The numeric doubled-polygon code has three edges per source dart. -/
@[simp] theorem xzzDoublePolygonNumericCode_edges_length
    (rotation : List ℕ) :
    (xzzDoublePolygonNumericCode rotation).edges.length =
      3 * rotation.length := by
  simp [xzzDoublePolygonNumericCode]
  omega

noncomputable def xzzTwiceProgram : Program ℕ ℕ N_booleanCSPCaiFuXZZDoublePolygonNumericProgram N_booleanCSPCaiFuXZZDoublePolygonNumericProgram :=
  add.comp ((Program.identity N_booleanCSPCaiFuXZZDoublePolygonNumericProgram).fanout (Program.identity N_booleanCSPCaiFuXZZDoublePolygonNumericProgram))

@[simp] theorem xzzTwiceProgram_run (value : ℕ) :
    xzzTwiceProgram.run value = 2 * value := by
  simp [xzzTwiceProgram]
  omega

noncomputable def xzzModTwoProgram : Program ℕ ℕ N_booleanCSPCaiFuXZZDoublePolygonNumericProgram N_booleanCSPCaiFuXZZDoublePolygonNumericProgram :=
  subtract.comp ((Program.identity N_booleanCSPCaiFuXZZDoublePolygonNumericProgram).fanout
    (xzzTwiceProgram.comp divTwo))

@[simp] theorem xzzModTwoProgram_run (value : ℕ) :
    xzzModTwoProgram.run value = value % 2 := by
  simp [xzzModTwoProgram]
  omega

noncomputable def xzzCopyZeroAddressProgram : Program ℕ ℕ N_booleanCSPCaiFuXZZDoublePolygonNumericProgram N_booleanCSPCaiFuXZZDoublePolygonNumericProgram := by
  let parityZero := equal.comp
    (xzzModTwoProgram.fanout (constant N_booleanCSPCaiFuXZZDoublePolygonNumericProgram N_booleanCSPCaiFuXZZDoublePolygonNumericProgram 0))
  let doubled := xzzTwiceProgram
  let evenValue := add.comp (doubled.fanout (constant N_booleanCSPCaiFuXZZDoublePolygonNumericProgram N_booleanCSPCaiFuXZZDoublePolygonNumericProgram 2))
  let oddValue := subtract.comp (doubled.fanout (constant N_booleanCSPCaiFuXZZDoublePolygonNumericProgram N_booleanCSPCaiFuXZZDoublePolygonNumericProgram 1))
  exact (selectByBool N_booleanCSPCaiFuXZZDoublePolygonNumericProgram).comp
    (parityZero.fanout (evenValue.fanout oddValue))

@[simp] theorem xzzCopyZeroAddressProgram_run (value : ℕ) :
    xzzCopyZeroAddressProgram.run value = xzzCopyZeroAddress value := by
  simp [xzzCopyZeroAddressProgram, xzzCopyZeroAddress]

noncomputable def xzzCopyOneAddressProgram : Program ℕ ℕ N_booleanCSPCaiFuXZZDoublePolygonNumericProgram N_booleanCSPCaiFuXZZDoublePolygonNumericProgram := by
  let parityZero := equal.comp
    (xzzModTwoProgram.fanout (constant N_booleanCSPCaiFuXZZDoublePolygonNumericProgram N_booleanCSPCaiFuXZZDoublePolygonNumericProgram 0))
  exact (selectByBool N_booleanCSPCaiFuXZZDoublePolygonNumericProgram).comp
    (parityZero.fanout (xzzTwiceProgram.fanout twoMulAddOne))

@[simp] theorem xzzCopyOneAddressProgram_run (value : ℕ) :
    xzzCopyOneAddressProgram.run value = xzzCopyOneAddress value := by
  simp [xzzCopyOneAddressProgram, xzzCopyOneAddress]

noncomputable def xzzPolygonSourceDartSlotProgram :
    Program ℕ ℕ N_booleanCSPCaiFuXZZDoublePolygonNumericProgram N_booleanCSPCaiFuXZZDoublePolygonNumericProgram := by
  let quarter := divTwo.comp divTwo
  exact add.comp ((xzzTwiceProgram.comp quarter).fanout
    xzzModTwoProgram)

@[simp] theorem xzzPolygonSourceDartSlotProgram_run (value : ℕ) :
    xzzPolygonSourceDartSlotProgram.run value =
      xzzPolygonSourceDartSlot value := by
  simp [xzzPolygonSourceDartSlotProgram, xzzPolygonSourceDartSlot]

noncomputable def xzzPolygonUsesRotationProgram :
    Program ℕ Bool N_booleanCSPCaiFuXZZDoublePolygonNumericProgram SymPlGH.boolBitEncoding :=
  equal.comp (xzzModTwoProgram.fanout
    (xzzModTwoProgram.comp divTwo))

@[simp] theorem xzzPolygonUsesRotationProgram_run (value : ℕ) :
    xzzPolygonUsesRotationProgram.run value =
      xzzPolygonUsesRotation value := by
  simp [xzzPolygonUsesRotationProgram, xzzPolygonUsesRotation]

noncomputable def xzzPolygonNumericRowProgram :
    Program (List ℕ × ℕ) (ℕ × ℕ)
      (SymPlGH.prodBitEncoding NL N_booleanCSPCaiFuXZZDoublePolygonNumericProgram) NN := by
  let rotation := projectFirst NL N_booleanCSPCaiFuXZZDoublePolygonNumericProgram
  let vertex := projectSecond NL N_booleanCSPCaiFuXZZDoublePolygonNumericProgram
  let source := xzzPolygonSourceDartSlotProgram.comp vertex
  let useRotation := xzzPolygonUsesRotationProgram.comp vertex
  let next := (selectFramedListGetD N_booleanCSPCaiFuXZZDoublePolygonNumericProgram 0).comp
    (source.fanout rotation)
  let target := (selectByBool N_booleanCSPCaiFuXZZDoublePolygonNumericProgram).comp
    (useRotation.fanout
      ((xzzCopyZeroAddressProgram.comp next).fanout
        (xzzCopyOneAddressProgram.comp source)))
  exact vertex.fanout target

@[simp] theorem xzzPolygonNumericRowProgram_run
    (rotation : List ℕ) (vertex : ℕ) :
    xzzPolygonNumericRowProgram.run (rotation, vertex) =
      (vertex, xzzPolygonSideTarget rotation vertex) := by
  simp [xzzPolygonNumericRowProgram, xzzPolygonSideTarget]

noncomputable def xzzExternalNumericRowProgram :
    Program ℕ (ℕ × ℕ) N_booleanCSPCaiFuXZZDoublePolygonNumericProgram NN :=
  twoMulAddOne.fanout xzzTwiceProgram

@[simp] theorem xzzExternalNumericRowProgram_run
    (dart : ℕ) :
    xzzExternalNumericRowProgram.run dart =
      (2 * dart + 1, 2 * dart) := by
  simp [xzzExternalNumericRowProgram]

noncomputable def xzzDoublePolygonNumericPayloadProgram :
    Program (List ℕ) (ℕ × List (ℕ × ℕ))
      NL (SymPlGH.prodBitEncoding U_booleanCSPCaiFuXZZDoublePolygonNumericProgram NNL) := by
  let positions := framedTablePositions
  let externalRows := (mapFramedList xzzExternalNumericRowProgram).comp positions
  let doubled := (appendFramedList N_booleanCSPCaiFuXZZDoublePolygonNumericProgram).comp
    ((Program.identity NL).fanout (Program.identity NL))
  let polygonPositions := positions.comp doubled
  let polygonRows := retainedWordRow xzzPolygonNumericRowProgram |>.comp
    ((Program.identity NL).fanout polygonPositions)
  let edges := (appendFramedList NN).comp
    (externalRows.fanout polygonRows)
  let length := framedListLengthUnary N_booleanCSPCaiFuXZZDoublePolygonNumericProgram
  let vertices := addUnary.comp (length.fanout length)
  exact vertices.fanout edges

@[simp] theorem xzzDoublePolygonNumericPayloadProgram_run
    (rotation : List ℕ) :
    xzzDoublePolygonNumericPayloadProgram.run rotation =
      (2 * rotation.length,
        (List.range rotation.length).map
          (fun dart => (2 * dart + 1, 2 * dart)) ++
        (List.range (2 * rotation.length)).map
          (fun vertex => (vertex, xzzPolygonSideTarget rotation vertex))) := by
  simp [xzzDoublePolygonNumericPayloadProgram]
  constructor
  · omega
  · rw [show rotation.length + rotation.length =
      2 * rotation.length by omega]
    simp

/-- The full doubled-polygon endpoint list is printed in standard TM2
from the physically framed numeric rotation table. Vertex count is
charged in unary; every output edge row is framed. -/
noncomputable def xzzDoublePolygonNumericCodeProgram :
    Program (List ℕ) GraphCode NL xzzCapNumericGraphEncoding where
  run := xzzDoublePolygonNumericCode
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := fun rotation : List ℕ => rotation)
      (function := xzzDoublePolygonNumericCode)
      (raw := xzzDoublePolygonNumericPayloadProgram.outputSize)
    · intro _; rfl
    · intro rotation
      rw [xzzDoublePolygonNumericPayloadProgram_run]
      rfl
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun rotation : List ℕ => rotation)
      (function := xzzDoublePolygonNumericCode)
      (raw := xzzDoublePolygonNumericPayloadProgram.polytime)
    · intro _; rfl
    · intro rotation
      rw [xzzDoublePolygonNumericPayloadProgram_run]
      rfl

/-- The double polygon program computes the double polygon numeric code. -/
@[simp] theorem xzzDoublePolygonNumericCodeProgram_run
    (rotation : List ℕ) :
    xzzDoublePolygonNumericCodeProgram.run rotation =
      xzzDoublePolygonNumericCode rotation := rfl

/-- Paid public graph word to the exact numeric doubled-polygon
endpoint-list formula. The rotation comes from the LR source machine. -/
noncomputable def caiFuXZZPublicDoublePolygonNumericProgram :
    Program CaiFuXZZCubicBipartitePlaneSource GraphCode
      caiFuXZZCubicBipartitePlaneSourceBitEncoding
      xzzCapNumericGraphEncoding :=
  xzzDoublePolygonNumericCodeProgram.comp
    ((projectFirst NL NL).comp caiFuXZZPublicRotationTablesProgram)

/-- The double polygon program computes the double polygon numeric code. -/
@[simp] theorem caiFuXZZPublicDoublePolygonNumericProgram_run
    (input : CaiFuXZZCubicBipartitePlaneSource) :
    caiFuXZZPublicDoublePolygonNumericProgram.run input =
      xzzDoublePolygonNumericCode
        (caiFuXZZPublicRotationTablesProgram.run input).1 := by
  simp [caiFuXZZPublicDoublePolygonNumericProgram]

end SymPlGH.Bridge
