module

public import SymPlGH.Bridge.Challenge.ChallengeVertex
public import SymPlGH.Source.Permutation.PermutationOrbitQuotientTransport
public import SymPlGH.Source.Permutation.PermutationCanonicalOrbitNumbering

/-!
# Numbering the active official rows by numeric map orbits

For unit-incidence codes, each nonempty row is one vertex orbit of the
rotation. The orbit quotient transports first through the edge-dart
numbering and then to the least-dart canonical orbit seeds. Nullary rows
are absent from both carriers and are accounted for separately.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source

/-- One positive-arity row on either shore of an official code. -/
abbrev ActiveRowIndex (code : RawCode) :=
  {i : Fin code.left.length // 0 < (code.left.get i).ports.length} ⊕
    {i : Fin code.right.length // 0 < (code.right.get i).ports.length}

/-- Reindex the two row-port orbit quotients by active official rows. -/
noncomputable def rowPortOrbitActiveRowEquiv (code : RawCode) :
    Permutation.OrbitQuotient
        (Equiv.Perm.sumCongr (rotateRowPorts code.left)
          (rotateRowPorts code.right)) ≃
      ActiveRowIndex code :=
  (Permutation.sumOrbitQuotientEquiv
    (rotateRowPorts code.left) (rotateRowPorts code.right)).trans
    (Equiv.sumCongr (rowOrbitEquiv code.left)
      (rowOrbitEquiv code.right))

/-- The active row equivalence sends the orbit of port `j` of left row `i` to the left active row
    `i`. -/
@[simp] theorem rowPortOrbitActiveRowEquiv_inl
    (code : RawCode) (i : Fin code.left.length)
    (j : Fin (code.left.get i).ports.length) :
    rowPortOrbitActiveRowEquiv code
      (⟦Sum.inl (⟨i, j⟩ : RowPort code.left)⟧) =
      Sum.inl ⟨i, Nat.zero_lt_of_lt j.isLt⟩ := rfl

/-- The active row equivalence sends the orbit of port `j` of right row `i` to the right active row
    `i`. -/
@[simp] theorem rowPortOrbitActiveRowEquiv_inr
    (code : RawCode) (i : Fin code.right.length)
    (j : Fin (code.right.get i).ports.length) :
    rowPortOrbitActiveRowEquiv code
      (⟦Sum.inr (⟨i, j⟩ : RowPort code.right)⟧) =
      Sum.inr ⟨i, Nat.zero_lt_of_lt j.isLt⟩ := rfl

/-- Unit incidence and row rotation identify active rows with the
orbit quotient of any matching official dart rotation. -/
noncomputable def activeRowDartOrbitEquiv
    (code : RawCode) (rotation : Equiv.Perm (Dart code))
    (hrotation : RotationMatches code rotation)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    ActiveRowIndex code ≃
      Permutation.OrbitQuotient rotation :=
  (rowPortOrbitActiveRowEquiv code).symm.trans
    (Permutation.orbitQuotientCongr
      (portsDartEquiv code hleft hright)
      (portsDartEquiv_intertwines code rotation
        hrotation hleft hright))

/-- Numbering darts transports the official rotation-orbit quotient
to the map rotation-permutation quotient. -/
noncomputable def dartOrbitNumericEquiv
    (code : RawCode) (rotation : Equiv.Perm (Dart code)) :
    Permutation.OrbitQuotient rotation ≃
      Permutation.OrbitQuotient
        ((toMapCode code rotation).rotationPermutation
          (toMapCode_wellFormed code rotation)) :=
  Permutation.orbitQuotientCongr (dartEquiv code)
    (fun dart => by
      change dartEquiv code (rotation dart) =
        (toMapCode code rotation).rotation
          (dartEquiv code dart)
      exact (toMapCode_rotation_dart code rotation dart).symm)

/-- Active official rows have the same concrete finite numbering as
the canonical numeric rotation-orbit seeds of the map code. -/
noncomputable def activeRowSeedEquiv
    (code : RawCode) (rotation : Equiv.Perm (Dart code))
    (hrotation : RotationMatches code rotation)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    ActiveRowIndex code ≃
      Fin (canonicalOrbitSeeds
        ((toMapCode code rotation).rotationPermutation
          (toMapCode_wellFormed code rotation))).length :=
  ((activeRowDartOrbitEquiv code rotation
      hrotation hleft hright).trans
    (dartOrbitNumericEquiv code rotation)).trans
    (canonicalOrbitEquiv
      ((toMapCode code rotation).rotationPermutation
        (toMapCode_wellFormed code rotation))).symm

end SymPlGH.Bridge
