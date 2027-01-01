module

public import SymPlGH.Source.Numeric.NumericMapVertexRepresentativesProgram
public import SymPlGH.Source.Permutation.PermutationCanonicalOrbitNumbering
public import SymPlGH.Source.Map.MapFaceDualCode

/-!
# Canonical finite numbering of physical faces

The face IDs of a well-formed map are the orbit minima of its face
successor. The same source-paid orbit-representative program used for
vertices prints these IDs when run on the face-dual rotation table.
The finite index carried by that list is equivalent to `NumericFace`.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Algorithm.Pfaffian
open scoped Classical

/-- Every canonical face-seed index denotes exactly one typed numeric
face, with no duplicated face coordinate. -/
noncomputable def canonicalNumericFaceEquiv
    (code : MapCode) (hwell : code.WellFormed) :
    Fin (canonicalOrbitSeeds
      (code.facePermutation hwell)).length ≃ NumericFace code :=
  (canonicalOrbitEquiv (code.facePermutation hwell)).trans
    (numericFaceEquiv code hwell).symm

end SymPlGH.Bridge
