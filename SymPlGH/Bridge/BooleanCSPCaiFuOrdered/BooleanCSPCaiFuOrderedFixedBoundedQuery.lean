module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedFixedBoundedSource
public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedOneQuery
public import SymPlGH.Reduction.ProgramRecoveryFiniteQuery

/-!
# Fixed-bound official planar query for one ordered path

A fixed degree budget makes the dynamic raw parity source into one
ordinary finite-palette `PlaneInput`. The budget is charged against
the original edge count and the selected path length; no final-code
size certificate is supplied separately.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

/-- The request is valid and its source respects the arity bound. -/
def CaiFuOrderedFixedBoundValid
    (P : Presentation 2) (maxArity : ℕ)
    (request : CaiFuOrderedPathRequest P.palette.right) : Prop :=
  request.val.1.val.edgeCount + 2 * request.val.2.2.2 ≤ maxArity

/-- Ordered path requests satisfying the fixed arity bound. -/
abbrev CaiFuOrderedFixedBoundRequest
    (P : Presentation 2) (maxArity : ℕ) :=
  {request : CaiFuOrderedPathRequest P.palette.right //
    CaiFuOrderedFixedBoundValid P maxArity request}

/-- The bit encoding of `CaiFuOrderedFixedBoundRequest P maxArity`. -/
noncomputable def caiFuOrderedFixedBoundRequestBitEncoding
    (P : Presentation 2) (maxArity : ℕ) :
    BitEncoding (CaiFuOrderedFixedBoundRequest P maxArity) :=
  (caiFuOrderedPathRequestBitEncoding P.palette.right).restrict
    (CaiFuOrderedFixedBoundValid P maxArity)

/-- The target of a bounded request has at most the bounded number of edges. -/
theorem caiFuOrderedFixedBoundRequest_targetEdgeBound
    (P : Presentation 2) (maxArity : ℕ)
    (scalar : P.K) (binaryLabel : Fin P.palette.right.length)
    (htable : P.palette.right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar)
    (request : CaiFuOrderedFixedBoundRequest P maxArity) :
    (caiFuOrderedRequestTarget P.palette.right scalar binaryLabel htable
      request.val).val.edgeCount ≤ maxArity := by
  have hstructure := (caiFuOrderedPhysicalPath_structure
    P.palette.right
      (request.val.val.1.arityNormalized P.palette.right)
      scalar binaryLabel htable
      (caiFuOriginalAdjacentRightPath
        (request.val.val.1.arityNormalized P.palette.right).val
        request.val.selected request.val.val.2.2.1
        request.val.val.2.2.2 request.val.bound)).1
  have hlength := caiFuOriginalAdjacentRightPath_length
    (request.val.val.1.arityNormalized P.palette.right).val
      request.val.selected request.val.val.2.2.1
      request.val.val.2.2.2 request.val.bound
  have hchords := caiFuOriginalAdjacentChordCount_le_length
    (request.val.val.1.arityNormalized P.palette.right)
      (caiFuOriginalAdjacentRightPath
        (request.val.val.1.arityNormalized P.palette.right).val
        request.val.selected request.val.val.2.2.1
        request.val.val.2.2.2 request.val.bound)
  rw [hlength] at hchords
  change caiFuOrderedRequestChordCount P.palette.right request.val ≤
    request.val.val.2.2.2 at hchords
  have horiginal :
      (request.val.val.1.arityNormalized P.palette.right).val.edgeCount =
        request.val.val.1.val.edgeCount := rfl
  change (caiFuOrderedRequestTarget P.palette.right scalar
      binaryLabel htable request.val).val.edgeCount =
      (request.val.val.1.arityNormalized P.palette.right).val.edgeCount +
        2 * caiFuOrderedRequestChordCount P.palette.right request.val at hstructure
  have hsource := request.property
  change request.val.val.1.val.edgeCount + 2 * request.val.val.2.2.2 ≤
    maxArity at hsource
  rw [hstructure, horiginal]
  omega

/-- The physical query is a genuine fixed-presentation planar
input, emitted in the official public bit encoding. -/
noncomputable def caiFuOrderedFixedBoundOfficialQueryProgram
    (P : Presentation 2) (maxArity : ℕ)
    (scalar : P.K) (binaryLabel : Fin P.palette.right.length)
    (htable : P.palette.right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar) :
    Program (CaiFuOrderedFixedBoundRequest P maxArity)
      (PlaneInput (caiFuBoundedEQcPresentation P maxArity))
      (caiFuOrderedFixedBoundRequestBitEncoding P maxArity)
      (planeInputBitEncoding
        (caiFuBoundedEQcPresentation P maxArity)) := by
  let right := P.palette.right
  let input := (caiFuOrderedPhysicalPacketProgram P scalar binaryLabel
    htable).restrictInput
      (predicate := CaiFuOrderedFixedBoundValid P maxArity)
  let target := (projectFirst (caiFuEQcRawSourceBitEncoding right)
    natBitEncoding).comp input
  let bounded := target.certifyOutput
    (predicate := fun value : CaiFuEQcRawSource right =>
      value.val.edgeCount ≤ maxArity) (by
    intro request
    simpa [target, input] using
      caiFuOrderedFixedBoundRequest_targetEdgeBound
        P maxArity scalar binaryLabel htable request)
  exact (caiFuFixedBoundedEQcRawToOfficialPlaneProgram
    P maxArity).comp bounded

/-- The official query program computes the bounded query. -/
@[simp] theorem caiFuOrderedFixedBoundOfficialQueryProgram_run
    (P : Presentation 2) (maxArity : ℕ)
    (scalar : P.K) (binaryLabel : Fin P.palette.right.length)
    (htable : P.palette.right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar)
    (request : CaiFuOrderedFixedBoundRequest P maxArity) :
    (caiFuOrderedFixedBoundOfficialQueryProgram P maxArity
      scalar binaryLabel htable).run request =
      CaiFuFixedBoundedEQcRawSource.toPlaneInput P maxArity
        ⟨caiFuOrderedRequestTarget P.palette.right scalar binaryLabel
          htable request.val,
          caiFuOrderedFixedBoundRequest_targetEdgeBound
            P maxArity scalar binaryLabel htable request⟩ := by
  simp only [caiFuOrderedFixedBoundOfficialQueryProgram,
    caiFuFixedBoundedEQcRawToOfficialPlaneProgram,
    planeInputRawBackedToOfficialProgram]
  rfl

end SymPlGH.Bridge
