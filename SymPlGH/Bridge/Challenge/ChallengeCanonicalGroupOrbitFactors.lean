module

public import SymPlGH.Bridge.Challenge.ChallengeActiveRowOrbitTensor
public import SymPlGH.Bridge.Map.MapGroupFaceGaugeWeightSum
public import SymPlGH.Source.Map.MapForwardOrbitTour
public import SymPlGH.Source.Permutation.PermutationCanonicalOrbitNumbering
/-!
# Official Holant rows as canonical map local factors

The numeric map's canonical local-factor construction consumes one
tensor per least-dart rotation orbit. An official positive-arity row
supplies exactly that tensor by looking up its ordered ports in the
canonical forward word.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Source.MapCode
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Core

/-- The official row tensor associated to a numeric dart is the tensor
of its canonical orbit number. On a canonical seed, this selects the
unique official row for that orbit. -/
noncomputable def officialNumericOrbitTensor
    {G K : Type} [Group G] [Zero K]
    {d : ℕ} (palette : Palette K d)
    (code : RawCode) (rotation : Equiv.Perm (Dart code))
    (hrotation : RotationMatches code rotation)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (states : Fin d ≃ G)
    (seedDart : Fin (toMapCode code rotation).dartCount)
    (word : List G) : K :=
  let p := (toMapCode code rotation).rotationPermutation
    (toMapCode_wellFormed code rotation)
  officialActiveRowOrbitTensor palette code rotation
    hrotation hleft hright states
    ((activeRowSeedEquiv code rotation hrotation
      hleft hright).symm
      (canonicalOrbitIndex p seedDart)) word

end SymPlGH.Bridge
