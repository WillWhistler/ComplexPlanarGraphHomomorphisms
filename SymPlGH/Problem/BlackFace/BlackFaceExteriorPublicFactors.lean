module

public import SymPlGH.Problem.BlackFace.BlackFacePublicContraction

/-!
# Public field, signed-edge and face factors of the open cut

The product over vertices keeps every occurrence of each field
mark. Negative edges are indexed by their actual public edge
positions. The other faces use one ordered matrix-unit word each.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Diagram.OrderedGadget SymPlGH.TwoSorted
open scoped BigOperators
open Classical

variable {l r d : ℕ} {P : Presentation l r}

/-- A block assignment of the public vertices: left vertices to `Fin l`, right vertices to `Fin r`. -/
abbrev PublicBlockAssignment (input : PlaneInput) (l r : ℕ) :=
  (Fin input.val.leftVertices → Fin l) × (Fin input.val.rightVertices → Fin r)

/-- The public vertices on both shores. -/
abbrev PublicBlockVertex (input : PlaneInput) := Fin input.val.leftVertices ⊕ Fin input.val.rightVertices

variable (input : FieldedInput P)
variable (negative : Fin input.graph.val.edges.length → Bool)

/-- One literal original edge whose face orientation is negative. -/
abbrev NegativePublicEdge := {e : Fin input.graph.val.edges.length // negative e = true}

/-- The fixed mark product at a vertex is read once, before the
chosen colour is copied to the incident signed arms and leaves. -/
def checkerboardPublicMoment (leftPhase : Fin l → P.field.K) (rightPhase : Fin r → P.field.K)
    (sigma : PublicBlockAssignment input.graph l r) : PublicBlockVertex input.graph → P.field.K :=
  Sum.elim (fun v => leftPhase (sigma.1 v) ^ (input.graph.val.leftDegree v / 2) *
    ((input.leftMarks v).map (fun i => P.leftFields.get i (sigma.1 v))).prod)
    (fun v => rightPhase (sigma.2 v) ^ (input.graph.val.rightDegree v / 2) *
      ((input.rightMarks v).map (fun i => P.rightFields.get i (sigma.2 v))).prod)

/-- The two original vertex colours seen by a literal negative edge. -/
def checkerboardNegativeEdgeValue (table : Fin l → Fin r → P.field.K)
    (sigma : PublicBlockAssignment input.graph l r) (edge : NegativePublicEdge input negative) : P.field.K :=
  let g := input.graph.val
  let valid := Classical.choose input.graph.property
  table (sigma.1 ⟨(g.edges.get edge.val).1,(valid edge.val).1⟩)
    (sigma.2 ⟨(g.edges.get edge.val).2,(valid edge.val).2⟩)

variable (basis : Domain d ≃ Fin l × Fin l) (column dualColumn : Fin l → Fin r → P.field.K)

end SymPlGH.Record
