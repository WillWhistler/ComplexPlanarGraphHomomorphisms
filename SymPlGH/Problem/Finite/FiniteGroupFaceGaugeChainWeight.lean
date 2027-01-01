module

public import SymPlGH.Problem.Finite.FiniteGroupFaceGaugeBasicRawWeight
public import SymPlGH.Problem.Finite.FiniteGroupSignedGateRowSemantics
public import Mathlib.Tactic

/-!
# Signed charge chains over the fixed face-gauge language

The numeric chain printer addresses vertices, while its gate labels
come from a fixed palette. On a finite assignment the printed equality
and gate rows have their native group-chain semantics, provided the
face rows have nonzero weight at every charged vertex used by the word.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

open SymPlGH.Core.RankedRootedTree
open scoped Classical

variable {G R : Type} {d faceCount vertexCount variableCount : ℕ}
    [Group G]

/-- Extend a finite CSP assignment to natural variable indices by
using the group identity beyond the declared range. -/
def finiteGroupAssignmentNat
    (states : Fin d ≃ G)
    (assignment : Fin variableCount → Fin d) : ℕ → G :=
  fun position =>
    if h : position < variableCount then
      states (assignment ⟨position, h⟩)
    else 1

/-- For a position in range, the numeric group assignment is the group state of the assignment at
    that position. -/
@[simp] theorem finiteGroupAssignmentNat_inRange
    (states : Fin d ≃ G)
    (assignment : Fin variableCount → Fin d)
    (position : ℕ) (hposition : position < variableCount) :
    finiteGroupAssignmentNat states assignment position =
      states (assignment ⟨position, hposition⟩) := by
  simp [finiteGroupAssignmentNat, hposition]

/-- Charge at a diagram vertex, read from the final coordinate of its
face-function scope. Vertex IDs outside the diagram are assigned the
identity so this is a total function on numeric charge letters. -/
def faceGaugeVertexCharge
    (states : Fin d ≃ G)
    (faces : Fin faceCount → GroupFaceFunction G R)
    (vertexFace : Fin vertexCount → Fin faceCount)
    (hostScope :
      (vertex : Fin vertexCount) →
        Fin ((faces (vertexFace vertex)).hostArity + 1) →
          Fin variableCount)
    (assignment : Fin variableCount → Fin d) : ℕ → G :=
  fun identifier =>
    if h : identifier < vertexCount then
      states (assignment
        (hostScope ⟨identifier, h⟩
          ⟨(faces (vertexFace ⟨identifier, h⟩)).hostArity,
            by omega⟩))
    else 1

/-- For a vertex in range, the face gauge vertex charge is the group state of the assignment at the
    last host variable of the vertex. -/
@[simp] theorem faceGaugeVertexCharge_inRange
    (states : Fin d ≃ G)
    (faces : Fin faceCount → GroupFaceFunction G R)
    (vertexFace : Fin vertexCount → Fin faceCount)
    (hostScope :
      (vertex : Fin vertexCount) →
        Fin ((faces (vertexFace vertex)).hostArity + 1) →
          Fin variableCount)
    (assignment : Fin variableCount → Fin d)
    (vertex : Fin vertexCount) :
    faceGaugeVertexCharge states faces vertexFace hostScope
        assignment vertex.val =
      states (assignment
        (hostScope vertex
          ⟨(faces (vertexFace vertex)).hostArity,
            by omega⟩)) := by
  simp [faceGaugeVertexCharge]

/-- Support of the face row attached to a diagram vertex. -/
def FaceGaugeVertexSupported
    [Zero R]
    (states : Fin d ≃ G)
    (faces : Fin faceCount → GroupFaceFunction G R)
    (vertexFace : Fin vertexCount → Fin faceCount)
    (hostScope :
      (vertex : Fin vertexCount) →
        Fin ((faces (vertexFace vertex)).hostArity + 1) →
          Fin variableCount)
    (assignment : Fin variableCount → Fin d) : ℕ → Prop :=
  fun identifier =>
    if h : identifier < vertexCount then
      (faces (vertexFace ⟨identifier, h⟩)).weight
        (fun port =>
          states (assignment (hostScope ⟨identifier, h⟩ port))) ≠ 0
    else False

omit [Group G] in
/-- A vertex is supported by the face gauge assignment exactly when the weight of its face at the
    states on its host scope is nonzero. -/
@[simp] theorem faceGaugeVertexSupported_inRange
    [Zero R]
    (states : Fin d ≃ G)
    (faces : Fin faceCount → GroupFaceFunction G R)
    (vertexFace : Fin vertexCount → Fin faceCount)
    (hostScope :
      (vertex : Fin vertexCount) →
        Fin ((faces (vertexFace vertex)).hostArity + 1) →
          Fin variableCount)
    (assignment : Fin variableCount → Fin d)
    (vertex : Fin vertexCount) :
    FaceGaugeVertexSupported states faces vertexFace hostScope
        assignment vertex.val ↔
      (faces (vertexFace vertex)).weight
        (fun port =>
          states (assignment (hostScope vertex port))) ≠ 0 := by
  simp [FaceGaugeVertexSupported]

end SymPlGH.Problem.CSP
