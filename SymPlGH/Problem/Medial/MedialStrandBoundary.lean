module

public import SymPlGH.Problem.Potts.PottsMedialSitePermutation
public import SymPlGH.Source.Map.MapFaceDualOrbitCounts
public import SymPlGH.Source.Map.MapModTwoPlanarFacePotential
public import SymPlGH.Source.Permutation.PermutationSystemInvariantModTwo

/-!
# Straight-ahead strands of a finite medial map

The source map has one four-port medial site per paired edge. Opposite
ports at a site and the wires between sites generate the straight-ahead
strands. A Boolean label on each strand yields one edge-difference bit
at each source dart. That bit is constant across a paired edge and has
zero boundary around both primal vertices and dual faces.
-/

@[expose] public section

namespace SymPlGH.Medial

open SymPlGH.Source
open SymPlGH.Source.Permutation
open SymPlGH.Problem.PottsMedial
open scoped Classical BigOperators

noncomputable section

/-- Continue straight across an edge site to the opposite port. -/
def oppositePorts {α : Type*} (pairing : Equiv.Perm α) :
    Equiv.Perm (α × Bool) where
  toFun port := (pairing port.1, port.2)
  invFun port := (pairing.symm port.1, port.2)
  left_inv port := by cases port; simp
  right_inv port := by cases port; simp

/-- The two moves generating straight-ahead medial strands. -/
noncomputable def strandSystem
    (code : MapCode) (hwell : code.WellFormed) :
    PermutationSystem (Fin code.dartCount × Bool) where
  left := oppositePorts (code.pairingPermutation hwell)
  right := wirePairing (code.rotationPermutation hwell)

end
end SymPlGH.Medial
