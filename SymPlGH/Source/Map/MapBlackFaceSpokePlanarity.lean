module

public import SymPlGH.Source.Map.MapFaceSpokeComponents
public import SymPlGH.Source.Map.MapDisjointSumJoin

/-!
# Certified plane map with black-face spokes

The numbered expansion preserves old corner positions, and its
connected components and Euler characteristic are certified by
the typed spoke construction. The ordinary face permutation of
the numbered map is exactly the declared white walks and black
triangles.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Source.MapCode

open Permutation

variable (map : MapCode) (well : map.WellFormed)
variable (bit : Fin map.dartCount → Bool)
variable (constant : ∀ d, bit (map.faceRotation d) = bit d)

private abbrev turn := map.facePermutation well
private abbrev pair := map.pairingPermutation well
private abbrev rotate := map.rotationPermutation well
private abbrev number {n : ℕ} (bit : Fin n → Bool) := Fintype.equivFin (FaceSpokeDart bit)
private abbrev expandedRotation := faceSpokeRotation bit (turn map well) constant (pair map well)

end SymPlGH.Source.MapCode
