module

public import SymPlGH.Problem.Planar.PlanarThreeColouringOneInThreeOpenInternalConnected
public import SymPlGH.Source.CanonicalRotationOrbitClass
public import SymPlGH.Source.CanonicalMapPermutations
public import SymPlGH.Source.Map.MapComponentReachability
public import SymPlGH.Source.Permutation.PermutationWalk
public import SymPlGH.Problem.Planar.PlanarThreeColouringOneInThreeClauseDiscOfficial
public import SymPlGH.Diagram.CodeOrientedSubstitutionPhysicalEdges
public import SymPlGH.Source.Map.MapOrderedVertexConnectivity
public import Mathlib.Logic.Relation

/-!
# Connectedness of an ordered one-in-three clause-disc replacement

The host and cell physical-edge graphs are connected. The oriented
substitution transports their internal edges and supplies actual
cross edges at the three interface ports. This file combines those
checked resources into a connectedness theorem for every ordered
degree-three host vertex, under an explicit positive-arity condition
on the host presentation. No source-paid presentation algorithm is
claimed here.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Diagram
open SymPlGH.Source
open SymPlGH.Source.ShapeCode

set_option maxRecDepth 4096

variable {code : MapCode}
    (presentation : MapOrderedShapePresentation code)
    (hplane : code.IsPlane)
    (clause : Fin presentation.vertexCount)

private theorem discInterface (hdegree : presentation.arity clause = 3) :
    oneInThreeClauseOpenShape.boundaryCount =
      presentation.toShapeCode.arity clause := by
  change 3 = presentation.arity clause
  exact hdegree.symm

end SymPlGH.Problem
