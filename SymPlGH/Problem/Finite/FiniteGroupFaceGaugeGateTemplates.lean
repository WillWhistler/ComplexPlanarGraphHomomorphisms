module

public import SymPlGH.Problem.Finite.FiniteGroupFaceGaugeLanguage
public import SymPlGH.Problem.Finite.FiniteGroupSignedGateWellFormed
public import Mathlib.Tactic

/-!
# Vertex templates for a fixed finite face-gauge language

The language has a fixed set of face-function labels. A diagram may use
one label at many vertices, each with its own host-variable scope. The
raw signed-chain compiler indexes templates by vertex ID, so its
vertex table stores a label and scope separately at every vertex.
-/

@[expose] public section

namespace SymPlGH.Problem.CSP

variable {G R : Type} {d faceCount vertexCount : ℕ}
    [Group G] [Zero R] [One R]

/-- Per-vertex templates into one fixed face-gauge language. -/
def faceGaugeLeftGateTemplates
    (faces : Fin faceCount → GroupFaceFunction G R)
    (vertexFace : Fin vertexCount → Fin faceCount)
    (hostScope :
      (vertex : Fin vertexCount) →
        Fin ((faces (vertexFace vertex)).hostArity + 1) → ℕ) :
    List SignedGateTemplate :=
  List.ofFn fun vertex : Fin vertexCount =>
    ((faceGaugeLeftGateLabel faceCount (vertexFace vertex)).val,
      List.ofFn (hostScope vertex))

omit [Group G] [Zero R] [One R] in
/-- There is one left gate template per vertex. -/
@[simp] theorem faceGaugeLeftGateTemplates_length
    (faces : Fin faceCount → GroupFaceFunction G R)
    (vertexFace : Fin vertexCount → Fin faceCount)
    (hostScope :
      (vertex : Fin vertexCount) →
        Fin ((faces (vertexFace vertex)).hostArity + 1) → ℕ) :
    (faceGaugeLeftGateTemplates faces vertexFace hostScope).length =
      vertexCount := by
  simp [faceGaugeLeftGateTemplates]

end SymPlGH.Problem.CSP
