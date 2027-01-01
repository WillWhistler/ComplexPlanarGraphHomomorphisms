module

public import SymPlGH.Problem.BlackFace.BlackFaceDecoratedProductProgram
public import SymPlGH.Problem.BlackFace.BlackFacePatchInsertion
public import SymPlGH.Problem.BlackFace.BlackFaceHostPatchValue
public import SymPlGH.Problem.BlackFace.BlackFacePreservedTours
public import SymPlGH.Problem.BlackFace.BlackFacePreservedDarts
public import SymPlGH.Problem.BlackFace.BlackFaceCollarConnectivity
public import SymPlGH.Source.ShapeSplitBoundaryMap
public import SymPlGH.Source.Substitution.RotationSplice
public import SymPlGH.Source.Map.MapComponentReachability
public import SymPlGH.Diagram.CodeGlueFoldFarPairing
public import SymPlGH.Diagram.CodeDisjoint
public import SymPlGH.Diagram.CodeGlueFold
public import SymPlGH.Source.ShapeReverseAllPortsPlanarity
public import SymPlGH.Diagram.CodeVertexExcisionEvaluation
public import SymPlGH.Diagram.CodeOrientedSubstitution
public import SymPlGH.Problem.BlackFace.BlackFacePatchConnectivity
public import SymPlGH.Problem.BlackFace.BlackFaceNumberedRecovery

/-!
# Applying a graft at an original numbered dart

The state is a closed circle-free plane diagram with opaque vertex
payloads. The next step rereads its exact numbered rows, applies the
graft, and exposes the same state type with the new plane certificate.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Diagram SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Algorithm.Pfaffian

/-- Geometry carried by a proof-erased labelled plane diagram. -/
def ClosedFaceLayoutValid (layout : FacePatchCode) : Prop :=
  ∃ well : layout.shape.WellFormed,
    (canonicalMap layout.shape well).IsPlane ∧ layout.shape.boundaryCount = 0 ∧ layout.shape.circles = 0

/-- Closed face layouts. -/
abbrev ClosedFaceLayout := { layout : FacePatchCode // ClosedFaceLayoutValid layout }

/-- The bit encoding of `ClosedFaceLayout`. -/
def closedFaceLayoutBits : BitEncoding ClosedFaceLayout :=
  BitEncoding.restrict facePatchCodeBits ClosedFaceLayoutValid

namespace ClosedFaceLayout

/-- The shape of a closed face layout is well formed. -/
theorem wellFormed (layout : ClosedFaceLayout) : layout.val.shape.WellFormed :=
  layout.property.elim fun well _ => well

/-- The map of a closed layout. -/
def map (layout : ClosedFaceLayout) : MapCode :=
  canonicalMap layout.val.shape layout.wellFormed

/-- The map of a closed face layout is plane. -/
theorem plane (layout : ClosedFaceLayout) : layout.map.IsPlane :=
  layout.property.elim fun _ facts => facts.1

/-- A closed face layout has no free circles. -/
theorem circle_free (layout : ClosedFaceLayout) : layout.val.shape.circles = 0 :=
  layout.property.elim fun _ facts => facts.2.2

/-- A closed face layout has no boundary. -/
theorem closed (layout : ClosedFaceLayout) : layout.val.shape.boundaryCount = 0 :=
  layout.property.elim fun _ facts => facts.2.1

end ClosedFaceLayout

/-- A graft address: a layout and a valid dart. -/
abbrev FaceGraftAddress := { request : ClosedFaceLayout × ℕ // request.2 < request.1.map.dartCount }

/-- Expose the certified numbered host word for exactly this addressed step. -/
def recoverFaceGraftInput (request : FaceGraftAddress) : CertifiedNumberedLabelledFace := by
  let layout := request.val.1
  let seed : Fin layout.map.dartCount := ⟨request.val.2,request.property⟩
  refine ⟨numberedFaceRecoveryProgram.run (layout.val,seed.val),layout.map,layout.plane,seed,?_,?_⟩
  · rw [numberedFaceRecoveryProgram_exact layout.val layout.wellFormed layout.closed seed]
    rfl
  · rw [numberedFaceRecoveryProgram_exact layout.val layout.wellFormed layout.closed seed]
    exact List.length_ofFn

variable {K : Type} [Zero K] {d : ℕ}
variable (product : (Fin 3 → Domain d) → K) (trace : (Fin 1 → Domain d) → K)
variable (product_word traceWord : FaceHostWord)

end SymPlGH.Record
