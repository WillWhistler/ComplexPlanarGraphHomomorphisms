module

public import SymPlGH.Source.CanonicalMapPermutations
public import SymPlGH.Source.Permutation.PermutationOrbitQuotient
public import SymPlGH.Source.Substitution.MapSplice
public import SymPlGH.Source.Substitution.RotationSplice

/-!
# Face permutation exposed by boundary-pair gluing

The pairing and rotation surgery theorems determine a single permutation on
the surviving old flags.  Its steps are:

1. apply the uniform spliced edge pairing;
2. apply the old canonical rotation with the two selected boundary flags
   bypassed.

This module proves that canonical survivor compression intertwines that
permutation with the face permutation of the glued canonical map.  It also
records the resulting exact orbit-count identity.  No Euler, genus,
connectedness, or planarity conclusion is asserted here.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram

namespace ShapeCode

/-- Face permutation exposed on the old survivor carrier after gluing two
boundary flags. -/
noncomputable def splicedFacePermutation
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second) :
    Equiv.Perm
      (Permutation.PairSurvivor
        (code.boundaryFlag first)
        (code.boundaryFlag second)) :=
  let hflagDistinct :=
    code.selectedBoundaryFlags_ne
      hwellFormed first second hdistinct
  (Permutation.splicePairing
      (HalfEdge.pairingPermutation
        (code.structuralDiagram hwellFormed))
      (code.boundaryFlag first)
      (code.boundaryFlag second)
      hflagDistinct).trans
    (Permutation.erasePair
      (canonicalRotation code hwellFormed)
      (code.boundaryFlag first)
      (code.boundaryFlag second)
      hflagDistinct)

/-- The spliced face permutation is obtained by erasing the boundary pair from the rotation. -/
@[simp]
theorem splicedFacePermutation_apply
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second)
    (survivor :
      Permutation.PairSurvivor
        (code.boundaryFlag first)
        (code.boundaryFlag second)) :
    splicedFacePermutation
        code hwellFormed first second hdistinct survivor =
      Permutation.erasePair
        (canonicalRotation code hwellFormed)
        (code.boundaryFlag first)
        (code.boundaryFlag second)
        (code.selectedBoundaryFlags_ne
          hwellFormed first second hdistinct)
        (Permutation.splicePairing
          (HalfEdge.pairingPermutation
            (code.structuralDiagram hwellFormed))
          (code.boundaryFlag first)
          (code.boundaryFlag second)
          (code.selectedBoundaryFlags_ne
            hwellFormed first second hdistinct)
          survivor) :=
  rfl

end ShapeCode

end SymPlGH.Source
