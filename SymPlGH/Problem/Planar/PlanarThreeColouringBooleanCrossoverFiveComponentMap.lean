module

public import SymPlGH.Problem.Planar.PlanarThreeColouringPaperOneWayConverterMap
public import SymPlGH.Problem.Planar.PlanarThreeColouringExclusiveCrossover
public import SymPlGH.Source.Map.MapDisjointSumJoin

/-!
# Physical five-component Boolean crossing skeleton

Four literal 152-dart Figure 14 converters meet the four rim vertices
of the 16-dart exclusive crossing. Each attachment identifies one
signal vertex across previously disconnected plane maps. The resulting
624-dart plane map has one 48-dart outer face containing the four
primary binary signals in cyclic order, and both frame pairs of every
converter. Corner reference routing and the white guard are further
physical operations; they are not included in this skeleton.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source

set_option maxRecDepth 8192

/-- West converter output joins the first exclusive rim vertex. -/
def booleanCrossWest : MapCode :=
  (exclusiveCrossoverCode.disjointSum paperOneWayConverterCode).joinVertexCorners
    (finSumFinEquiv (Sum.inl (⟨7, by decide⟩ : Fin 16)))
    (finSumFinEquiv (Sum.inr (⟨106, by decide⟩ : Fin 152)))

/-- The west component is plane. -/
theorem booleanCrossWest_isPlane : booleanCrossWest.IsPlane :=
  exclusiveCrossoverCode.disjointSum_joinVertexCorners_isPlane
    paperOneWayConverterCode exclusiveCrossoverCode_isPlane
      paperOneWayConverterCode_isPlane
        ⟨7, by decide⟩ ⟨106, by decide⟩

/-- North converter output joins the second rim vertex. -/
def booleanCrossNorth : MapCode :=
  (booleanCrossWest.disjointSum paperOneWayConverterCode).joinVertexCorners
    (finSumFinEquiv (Sum.inl (⟨1, by decide⟩ : Fin 168)))
    (finSumFinEquiv (Sum.inr (⟨106, by decide⟩ : Fin 152)))

/-- The north component is plane. -/
theorem booleanCrossNorth_isPlane : booleanCrossNorth.IsPlane :=
  booleanCrossWest.disjointSum_joinVertexCorners_isPlane
    paperOneWayConverterCode booleanCrossWest_isPlane
      paperOneWayConverterCode_isPlane
        ⟨1, by decide⟩ ⟨106, by decide⟩

/-- East converter output joins the third rim vertex. -/
def booleanCrossEast : MapCode :=
  (booleanCrossNorth.disjointSum paperOneWayConverterCode).joinVertexCorners
    (finSumFinEquiv (Sum.inl (⟨3, by decide⟩ : Fin 320)))
    (finSumFinEquiv (Sum.inr (⟨106, by decide⟩ : Fin 152)))

/-- The east component is plane. -/
theorem booleanCrossEast_isPlane : booleanCrossEast.IsPlane :=
  booleanCrossNorth.disjointSum_joinVertexCorners_isPlane
    paperOneWayConverterCode booleanCrossNorth_isPlane
      paperOneWayConverterCode_isPlane
        ⟨3, by decide⟩ ⟨106, by decide⟩

/-- South converter output joins the fourth rim vertex. -/
def booleanCrossFiveComponentCode : MapCode :=
  (booleanCrossEast.disjointSum paperOneWayConverterCode).joinVertexCorners
    (finSumFinEquiv (Sum.inl (⟨5, by decide⟩ : Fin 472)))
    (finSumFinEquiv (Sum.inr (⟨106, by decide⟩ : Fin 152)))

/-- The five-component crossover map is plane. -/
theorem booleanCrossFiveComponentCode_isPlane :
    booleanCrossFiveComponentCode.IsPlane :=
  booleanCrossEast.disjointSum_joinVertexCorners_isPlane
    paperOneWayConverterCode booleanCrossEast_isPlane
      paperOneWayConverterCode_isPlane
        ⟨5, by decide⟩ ⟨106, by decide⟩

end SymPlGH.Problem
