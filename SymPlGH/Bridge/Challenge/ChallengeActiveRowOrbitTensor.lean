module

public import SymPlGH.Bridge.Challenge.ChallengeGroupRowOrbitTensor
public import SymPlGH.Bridge.Challenge.ChallengeActiveRowOrbitNumbering
public import SymPlGH.Bridge.Challenge.ChallengeGroupMapLabels
public import SymPlGH.Statement.NullaryFactor
/-!
# Local tensors on the canonical words of active official rows

Every positive-arity official row has a canonical numeric rotation
word. The tensor for that word reads each port by its numeric dart,
then applies the original ordered table. Right-shore decoding retains
its group inverse.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Core

/-- A local tensor for one active official row, expressed on the
canonical forward word of its numeric rotation orbit. -/
noncomputable def officialActiveRowOrbitTensor
    {G K : Type} [Group G] [Zero K]
    {d : ℕ} (palette : Palette K d)
    (code : RawCode) (rotation : Equiv.Perm (Dart code))
    (hrotation : RotationMatches code rotation)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (states : Fin d ≃ G)
    (row : ActiveRowIndex code) (word : List G) : K :=
  match row with
  | Sum.inl i =>
      let p := (toMapCode code rotation).rotationPermutation
        (toMapCode_wellFormed code rotation)
      let tour := MapCode.orbitPortList p
        ((canonicalOrbitSeeds p).get
          (activeRowSeedEquiv code rotation hrotation
            hleft hright (Sum.inl i)))
      officialGroupRowOrbitTensor palette.left code rotation
        states false (code.left.get i.1) tour
        (fun j => by
          simpa [tour, edgeAt] using
            leftPort_mem_canonicalOrbitWord code rotation
              hrotation hleft hright i.1 i.2 j) word
  | Sum.inr i =>
      let p := (toMapCode code rotation).rotationPermutation
        (toMapCode_wellFormed code rotation)
      let tour := MapCode.orbitPortList p
        ((canonicalOrbitSeeds p).get
          (activeRowSeedEquiv code rotation hrotation
            hleft hright (Sum.inr i)))
      officialGroupRowOrbitTensor palette.right code rotation
        states true (code.right.get i.1) tour
        (fun j => by
          simpa [tour, edgeAt] using
            rightPort_mem_canonicalOrbitWord code rotation
              hrotation hleft hright i.1 i.2 j) word

end SymPlGH.Bridge
