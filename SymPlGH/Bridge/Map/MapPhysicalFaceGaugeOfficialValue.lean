module

public import SymPlGH.Bridge.Map.MapPhysicalFaceGaugeSolvedValue
public import SymPlGH.Bridge.Map.MapPrimalRootChargeProduct
public import SymPlGH.Core.Finite.FiniteGroupTreeChargeTriangular
public import SymPlGH.Bridge.Map.MapGroupFaceGaugeWeightSum
public import SymPlGH.Source.Map.MapForwardOrbitTour
public import SymPlGH.Bridge.Challenge.ChallengeCanonicalGroupOrbitFactors

/-!
# Matching physical face-gauge rows with official local tensors

The face-gauge compiler uses a parent-last physical rotation of each
official vertex row. This module compares its split-last tensor
factor with the canonical forward official tensor under an exact
cyclic-table match.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Source.MapCode
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Problem.CSP
open SymPlGH.Core
open SymPlGH.Core.RankedRootedTree
open scoped Classical BigOperators

variable {code : MapCode} {hwell : code.WellFormed}
    (certificate : MapTreeCotreeCertificate code hwell)

/-- The physical tensor selected by an official row, with the
tree-cotree choice of first slot. The final input of the split record
is the vertex charge. -/
noncomputable def officialPhysicalFaceGaugeTensor
    {G R : Type} [Group G] [Zero R] {d : ℕ}
    (palette : Palette R d)
    (raw : RawCode)
    (rotation : Equiv.Perm (Dart raw))
    (hrotation : RotationMatches raw rotation)
    (hleft : ∀ edge : Fin raw.edgeCount,
      (sidePorts raw.left).count edge = 1)
    (hright : ∀ edge : Fin raw.edgeCount,
      (sidePorts raw.right).count edge = 1)
    (states : Fin d ≃ G)
    (certificate : MapTreeCotreeCertificate
      (toMapCode raw rotation)
      (toMapCode_wellFormed raw rotation))
    (vertex : NumericMapVertex (toMapCode raw rotation))
    (word : List G × G) : R :=
  cyclicallyRotatedTensor
    (orbitPortList
      ((toMapCode raw rotation).rotationPermutation
        (toMapCode_wellFormed raw rotation))
      vertex.val).length
    (certificate.primalPhysicalRotationOffset vertex)
    (officialNumericOrbitTensor palette raw rotation
      hrotation hleft hright states vertex.val)
    (word.1 ++ [word.2])

end SymPlGH.Bridge
