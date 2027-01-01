module

public import SymPlGH.Bridge.Gaussian.GaussianOrdinaryVertexParityTargets
public import SymPlGH.Complexity.Structured.FramedListLength

/-!
# Costed vertex-incidence endpoints for ordinary chart parity

Every physical edge contributes one column to the binary vertex
parity system. The source is its left row number and the target is
its right row number offset by the number of left rows. The left
port table acts only as an edge-count driver: indexed lookup then
prints columns in canonical edge-number order, independent of the
row-port order on either shore.
-/

@[expose] public section

namespace SymPlGH.Bridge.Gaussian

open SymPlGH.Statement
open SymPlGH.Problem.Matching
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_gaussianOrdinaryVertexParityEndpoints := natBitEncoding
abbrev NN_gaussianOrdinaryVertexParityEndpoints := prodBitEncoding N_gaussianOrdinaryVertexParityEndpoints N_gaussianOrdinaryVertexParityEndpoints
abbrev LNN_gaussianOrdinaryVertexParityEndpoints := listBitEncoding NN_gaussianOrdinaryVertexParityEndpoints
abbrev Port_gaussianOrdinaryVertexParityEndpoints := prodBitEncoding N_gaussianOrdinaryVertexParityEndpoints NN_gaussianOrdinaryVertexParityEndpoints
abbrev LP_gaussianOrdinaryVertexParityEndpoints := listBitEncoding Port_gaussianOrdinaryVertexParityEndpoints
abbrev Context_gaussianOrdinaryVertexParityEndpoints := prodBitEncoding
  (prodBitEncoding LP_gaussianOrdinaryVertexParityEndpoints LP_gaussianOrdinaryVertexParityEndpoints) N_gaussianOrdinaryVertexParityEndpoints
abbrev IndexedPort_gaussianOrdinaryVertexParityEndpoints := prodBitEncoding N_gaussianOrdinaryVertexParityEndpoints Port_gaussianOrdinaryVertexParityEndpoints
abbrev GaussianOrdinaryVertexParityEndpoints.Input := prodBitEncoding Context_gaussianOrdinaryVertexParityEndpoints IndexedPort_gaussianOrdinaryVertexParityEndpoints
open GaussianOrdinaryVertexParityEndpoints

/-- Total endpoint function on numeric port tables. -/
def numericOrdinaryVertexEndpointPair
    (leftTable rightTable : List NumericPortRecord)
    (leftCount edge : ℕ) : ℕ × ℕ :=
  ((numericPortLookup edge leftTable).2.1,
    leftCount + (numericPortLookup edge rightTable).2.1)

/-- Standard TM2 for one canonical edge's two vertex indices. -/
noncomputable def numericOrdinaryVertexEndpointAtProgram :
    Program (((List NumericPortRecord ×
      List NumericPortRecord) × ℕ) ×
        (ℕ × NumericPortRecord))
      (ℕ × ℕ) Input NN_gaussianOrdinaryVertexParityEndpoints := by
  let context : Program _ _ Input Context_gaussianOrdinaryVertexParityEndpoints :=
    projectFirst Context_gaussianOrdinaryVertexParityEndpoints IndexedPort_gaussianOrdinaryVertexParityEndpoints
  let indexed : Program _ _ Input IndexedPort_gaussianOrdinaryVertexParityEndpoints :=
    projectSecond Context_gaussianOrdinaryVertexParityEndpoints IndexedPort_gaussianOrdinaryVertexParityEndpoints
  let edge : Program _ _ Input N_gaussianOrdinaryVertexParityEndpoints :=
    (projectFirst N_gaussianOrdinaryVertexParityEndpoints Port_gaussianOrdinaryVertexParityEndpoints).comp indexed
  let tables : Program _ _ Input (prodBitEncoding LP_gaussianOrdinaryVertexParityEndpoints LP_gaussianOrdinaryVertexParityEndpoints) :=
    (projectFirst (prodBitEncoding LP_gaussianOrdinaryVertexParityEndpoints LP_gaussianOrdinaryVertexParityEndpoints) N_gaussianOrdinaryVertexParityEndpoints).comp context
  let leftCount : Program _ _ Input N_gaussianOrdinaryVertexParityEndpoints :=
    (projectSecond (prodBitEncoding LP_gaussianOrdinaryVertexParityEndpoints LP_gaussianOrdinaryVertexParityEndpoints) N_gaussianOrdinaryVertexParityEndpoints).comp context
  let leftTable : Program _ _ Input LP_gaussianOrdinaryVertexParityEndpoints :=
    (projectFirst LP_gaussianOrdinaryVertexParityEndpoints LP_gaussianOrdinaryVertexParityEndpoints).comp tables
  let rightTable : Program _ _ Input LP_gaussianOrdinaryVertexParityEndpoints :=
    (projectSecond LP_gaussianOrdinaryVertexParityEndpoints LP_gaussianOrdinaryVertexParityEndpoints).comp tables
  let leftRecord : Program _ _ Input Port_gaussianOrdinaryVertexParityEndpoints :=
    numericPortLookupProgram.comp (edge.fanout leftTable)
  let rightRecord : Program _ _ Input Port_gaussianOrdinaryVertexParityEndpoints :=
    numericPortLookupProgram.comp (edge.fanout rightTable)
  let rowOf : Program NumericPortRecord ℕ Port_gaussianOrdinaryVertexParityEndpoints N_gaussianOrdinaryVertexParityEndpoints :=
    (projectFirst N_gaussianOrdinaryVertexParityEndpoints N_gaussianOrdinaryVertexParityEndpoints).comp (projectSecond N_gaussianOrdinaryVertexParityEndpoints NN_gaussianOrdinaryVertexParityEndpoints)
  let source : Program _ _ Input N_gaussianOrdinaryVertexParityEndpoints := rowOf.comp leftRecord
  let target : Program _ _ Input N_gaussianOrdinaryVertexParityEndpoints :=
    add.comp (leftCount.fanout (rowOf.comp rightRecord))
  exact source.fanout target

/-- The endpoint program finds the two vertex endpoints of an edge. -/
@[simp] theorem numericOrdinaryVertexEndpointAtProgram_run
    (leftTable rightTable : List NumericPortRecord)
    (leftCount edge : ℕ) (record : NumericPortRecord) :
    numericOrdinaryVertexEndpointAtProgram.run
        (((leftTable, rightTable), leftCount),
          (edge, record)) =
      numericOrdinaryVertexEndpointPair
        leftTable rightTable leftCount edge := rfl

/-- Total semantic endpoint list. The first shore's port count is
the driver length, while the enumerated index is the edge number. -/
def numericOrdinaryVertexEndpointPairs
    (code : NumericCode) : List (ℕ × ℕ) :=
  let leftTable := numericPortTable code.2.1
  let rightTable := numericPortTable code.2.2
  leftTable.mapIdx fun edge _ =>
    numericOrdinaryVertexEndpointPair
      leftTable rightTable code.2.1.length edge

/-- Costed endpoint printer, with one record per physical edge on
every unit-incidence code. -/
noncomputable def numericOrdinaryVertexEndpointPairsProgram :
    Program NumericCode (List (ℕ × ℕ))
      numericCodeBitEncoding LNN_gaussianOrdinaryVertexParityEndpoints := by
  let leftRows := numericSideProgram false
  let rightRows := numericSideProgram true
  let leftTable := numericPortTableProgram.comp leftRows
  let rightTable := numericPortTableProgram.comp rightRows
  let leftCount :=
    (lengthFramedList numericRowBitEncoding).comp leftRows
  let indexed := (enumerateFramedList Port_gaussianOrdinaryVertexParityEndpoints).comp leftTable
  let context := (leftTable.fanout rightTable).fanout leftCount
  exact (retainedWordRow
    numericOrdinaryVertexEndpointAtProgram).comp
      (context.fanout indexed)

/-- The endpoint pairs program lists the vertex endpoints of all edges. -/
@[simp] theorem numericOrdinaryVertexEndpointPairsProgram_run
    (code : NumericCode) :
    numericOrdinaryVertexEndpointPairsProgram.run code =
      numericOrdinaryVertexEndpointPairs code := by
  simp only [numericOrdinaryVertexEndpointPairsProgram,
    Program.comp_run, Program.fanout_run,
    retainedWordRow_run, enumerateFramedList_run,
    numericPortTableProgram_run,
    lengthFramedList_run, numericSideProgram]
  rw [numericOrdinaryVertexEndpointPairs,
    List.mapIdx_eq_ofFn, List.map_ofFn,
    List.mapIdx_eq_ofFn]
  congr 1

/-- Exact-byte transport to the dependent public code. -/
noncomputable def rawCodeOrdinaryVertexEndpointPairsProgram :
    Program RawCode (List (ℕ × ℕ))
      rawCodeBitEncoding LNN_gaussianOrdinaryVertexParityEndpoints where
  run code := numericOrdinaryVertexEndpointPairsProgram.run
    code.toNumeric
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := RawCode.toNumeric)
      (rawFunction :=
        numericOrdinaryVertexEndpointPairsProgram.run)
      (function := fun code : RawCode =>
        numericOrdinaryVertexEndpointPairsProgram.run
          code.toNumeric)
    · exact rawCode_toNumeric_encode
    · intro code
      rfl
    · exact numericOrdinaryVertexEndpointPairsProgram.outputSize
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := RawCode.toNumeric)
      (rawFunction :=
        numericOrdinaryVertexEndpointPairsProgram.run)
      (function := fun code : RawCode =>
        numericOrdinaryVertexEndpointPairsProgram.run
          code.toNumeric)
    · exact rawCode_toNumeric_encode
    · intro code
      rfl
    · exact numericOrdinaryVertexEndpointPairsProgram.polytime

/-- The endpoint pairs program computes the vertex endpoint pairs of the numeric code. -/
@[simp] theorem rawCodeOrdinaryVertexEndpointPairsProgram_run
    (code : RawCode) :
    rawCodeOrdinaryVertexEndpointPairsProgram.run code =
      numericOrdinaryVertexEndpointPairs code.toNumeric := by
  exact numericOrdinaryVertexEndpointPairsProgram_run code.toNumeric

/-- On an official unit-incidence code, canonical edge `e` has the
row indices found by the two proof-side inverse port maps. -/
theorem rawCodeOrdinaryVertexEndpointPairs_official
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    rawCodeOrdinaryVertexEndpointPairsProgram.run code =
      List.ofFn (fun edge : Fin code.edgeCount =>
        (((sidePortEquiv code.left hleft).symm edge).1.val,
         code.left.length +
           ((sidePortEquiv code.right hright).symm edge).1.val)) := by
  rw [rawCodeOrdinaryVertexEndpointPairsProgram_run]
  unfold numericOrdinaryVertexEndpointPairs
  rw [List.mapIdx_eq_ofFn]
  have hlen := numericRawPortTable_length code hleft
  rw [hlen]
  apply congrArg List.ofFn
  funext edge
  have hl := numericPortLookup_rawRows code.left hleft
    ((sidePortEquiv code.left hleft).symm edge)
  have hr := numericPortLookup_rawRows code.right hright
    ((sidePortEquiv code.right hright).symm edge)
  have heleft :
      edgeAt code.left
        ((sidePortEquiv code.left hleft).symm edge) = edge := by
    change (sidePortEquiv code.left hleft)
      ((sidePortEquiv code.left hleft).symm edge) = edge
    exact Equiv.apply_symm_apply _ _
  have heright :
      edgeAt code.right
        ((sidePortEquiv code.right hright).symm edge) = edge := by
    change (sidePortEquiv code.right hright)
      ((sidePortEquiv code.right hright).symm edge) = edge
    exact Equiv.apply_symm_apply _ _
  rw [heleft] at hl
  rw [heright] at hr
  simp only [RawCode.toNumeric, numericOrdinaryVertexEndpointPair]
  rw [hl, hr]
  simp

end SymPlGH.Bridge.Gaussian
