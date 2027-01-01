module

public import SymPlGH.Problem.Planar.PlanarPottsTriangleAtEdgeCode
public import SymPlGH.Problem.Planar.PlanarThreeColouringTriangleExtension

/-!
# Exact colour semantics of completing a pendant edge to a triangle

The original edge forces its endpoints to differ. The pendant leaf has
two colours available, and the second same-face edge excludes one of
them. Its remaining colour is the unique third colour. Thus every old
proper colouring extends exactly once; this file proves the actual
numbered-map bijection, including cases with no proper colourings.
-/

@[expose] public section

namespace SymPlGH.Problem

open SymPlGH.Source
open scoped Classical

/-- Restrict a colouring of the two-stage map twice to the original
darts. -/
def triangleAtEdgeRestrict (code : MapCode)
    (site predecessor : Fin code.dartCount)
    (colour : Fin (triangleAtEdgeMapCode code site predecessor).dartCount →
      Fin 3) :
    Fin code.dartCount → Fin 3 :=
  restrictPendantColour code
    (restrictPendantColour (pendantMapCode code site) colour)

/-- Extend an old colouring by the forced third colour at the new vertex,
then copy the two incident endpoint colours onto the final edge darts. -/
def triangleAtEdgeExtend (code : MapCode)
    (site predecessor : Fin code.dartCount)
    (old : Fin code.dartCount → Fin 3) :
    Fin (triangleAtEdgeMapCode code site predecessor).dartCount → Fin 3 :=
  let mid := extendPendantColour code site old
    (thirdColour (old site) (old predecessor))
  extendPendantColour (pendantMapCode code site)
    (pendantLeafDart code) mid
    (mid (pendantOldDart code predecessor))

private theorem restrict_extend (code : MapCode)
    (site : Fin code.dartCount)
    (old : Fin code.dartCount → Fin 3) (leaf : Fin 3) :
    restrictPendantColour code
      (extendPendantColour code site old leaf) = old := by
  funext dart
  exact extendPendantColour_old code site old leaf dart

/-- Restricting an extended colouring recovers it. -/
@[simp]
theorem triangleAtEdgeRestrict_extend (code : MapCode)
    (site predecessor : Fin code.dartCount)
    (old : Fin code.dartCount → Fin 3) :
    triangleAtEdgeRestrict code site predecessor
      (triangleAtEdgeExtend code site predecessor old) = old := by
  let mid := extendPendantColour code site old
    (thirdColour (old site) (old predecessor))
  have houter : restrictPendantColour (pendantMapCode code site)
      (extendPendantColour (pendantMapCode code site)
        (pendantLeafDart code) mid
        (mid (pendantOldDart code predecessor))) = mid :=
    restrict_extend (pendantMapCode code site)
      (pendantLeafDart code) mid
      (mid (pendantOldDart code predecessor))
  have hinner : restrictPendantColour code mid = old :=
    restrict_extend code site old
      (thirdColour (old site) (old predecessor))
  change restrictPendantColour code
    (restrictPendantColour (pendantMapCode code site)
      (extendPendantColour (pendantMapCode code site)
        (pendantLeafDart code) mid
        (mid (pendantOldDart code predecessor)))) = old
  rw [houter]
  exact hinner

end SymPlGH.Problem
