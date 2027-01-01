module

public import SymPlGH.Problem.Planar.PlanarPottsAnchor
public import SymPlGH.Source.CanonicalRotation
public import SymPlGH.Diagram.CodeBoundaryRelabel
public import SymPlGH.Source.Permutation.PermutationSigmaOrbit
public import SymPlGH.Diagram.CodePairingWireEnumeration

/-!
# Vertex-colour coordinates for a closed ordered shape

Every vertex has an actual port. A proper colouring of the canonical
closed map is therefore uniquely determined by one colour per vertex.
The remaining condition is exactly the inequality at every physical
paired edge. This change of coordinates has factor one and will be
used to split a clause substitution into surviving host and inserted
cell vertex blocks.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source
open SymPlGH.Diagram

/-- Read the colour of the attached internal vertex. The impossible
boundary branch is discharged by the closed-shape certificate. -/
def closedShapeAttachedColour
    (code : ShapeCode) (hclosed : code.boundaryCount = 0)
    (vertexColour : Fin code.vertexCount → Fin 3)
    (flag : Fin code.flag_count) : Fin 3 :=
  (code.attach flag).elim vertexColour
    (fun boundary => Fin.elim0 (Fin.cast hclosed boundary))

/-- Every port flag of a vertex of a closed shape receives the vertex colour. -/
@[simp] theorem closedShapeAttachedColour_port
    (code : ShapeCode) (hwell : code.WellFormed)
    (hclosed : code.boundaryCount = 0)
    (vertexColour : Fin code.vertexCount → Fin 3)
    (vertex : Fin code.vertexCount)
    (port : Fin (code.arity vertex)) :
    closedShapeAttachedColour code hclosed vertexColour
      (code.portFlag vertex port) = vertexColour vertex := by
  simp [closedShapeAttachedColour, hwell.attach_portFlag]

end SymPlGH.Problem
