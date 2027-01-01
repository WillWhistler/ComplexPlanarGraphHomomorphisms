module

public import SymPlGH.Bridge.PottsSourceOrderedVertexAtProgram
public import SymPlGH.Source.Permutation.PermutationCanonicalOrbitNumbering

/-!
# Source-paid canonical orbit-graph vertex lookup

The earlier ordered-presentation machine already computes a vertex
number at any public dart. Its attachment theorem identifies that
number with the list position of the dart's least rotation-orbit
representative. Thus the same standard TM2 supplies the canonical
graph-matrix vertex index.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem
open SymPlGH.Source

/-- The source-paid ordered vertex lookup computes exactly the
canonical orbit index used by the Potts graph-value theorem. -/
theorem pottsSourceOrderedVertexAtProgram_canonicalOrbitIndex
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    pottsSourceOrderedVertexAtProgram.run (input, dart.val) =
      (canonicalOrbitIndex
        (input.val.rotationPermutation input.property.1) dart).val := by
  rw [pottsSourceOrderedVertexAtProgram_correct]
  have hattach := input.val.canonical_ordered_attachment_code
    input.property.1 dart
  change 2 *
      ((pottsSourceOrderedPresentation input).flagEquiv.symm dart).1.val =
    2 * (canonicalOrbitSeeds
      (input.val.rotationPermutation input.property.1)).idxOf
        (SymPlGH.Algorithm.Pfaffian.permutationOrbitId
          (input.val.rotationPermutation input.property.1) dart) at hattach
  change ((pottsSourceOrderedPresentation input).flagEquiv.symm dart).1.val =
    (canonicalOrbitSeeds
      (input.val.rotationPermutation input.property.1)).idxOf
        (SymPlGH.Algorithm.Pfaffian.permutationOrbitId
          (input.val.rotationPermutation input.property.1) dart)
  omega

end SymPlGH.Bridge
