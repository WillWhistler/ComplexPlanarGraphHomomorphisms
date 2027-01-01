module

public import SymPlGH.Bridge.Challenge.ChallengeActiveRowOrbitNumbering
public import SymPlGH.Source.Map.MapCanonicalOrbitIndexMembership

/-!
# Every official row port lies in its canonical numeric orbit

The row-to-orbit equivalence sends every ordered port of a positive
arity row to the same numeric rotation orbit. Thus the canonical
forward orbit word contains every group label consumed by that row.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source

/-- The active row orbit equivalence sends a left port to the orbit of its dart. -/
theorem activeRowDartOrbitEquiv_inl_port
    (code : RawCode) (rotation : Equiv.Perm (Dart code))
    (hrotation : RotationMatches code rotation)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (i : Fin code.left.length)
    (hi : 0 < (code.left.get i).ports.length)
    (j : Fin (code.left.get i).ports.length) :
    activeRowDartOrbitEquiv code rotation
        hrotation hleft hright (Sum.inl ⟨i, hi⟩) =
      (⟦(edgeAt code.left ⟨i, j⟩, false)⟧ :
        Permutation.OrbitQuotient rotation) := by
  have hrow : rowPortOrbitActiveRowEquiv code
      (⟦Sum.inl (⟨i, j⟩ : RowPort code.left)⟧) =
        Sum.inl ⟨i, hi⟩ := by
    simpa using rowPortOrbitActiveRowEquiv_inl code i j
  rw [← hrow]
  simp only [activeRowDartOrbitEquiv, Equiv.trans_apply,
    Equiv.symm_apply_apply, Permutation.orbitQuotientCongr_apply,
    portsDartEquiv_inl]

/-- The active row orbit equivalence sends a right port to the orbit of its dart. -/
theorem activeRowDartOrbitEquiv_inr_port
    (code : RawCode) (rotation : Equiv.Perm (Dart code))
    (hrotation : RotationMatches code rotation)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (i : Fin code.right.length)
    (hi : 0 < (code.right.get i).ports.length)
    (j : Fin (code.right.get i).ports.length) :
    activeRowDartOrbitEquiv code rotation
        hrotation hleft hright (Sum.inr ⟨i, hi⟩) =
      (⟦(edgeAt code.right ⟨i, j⟩, true)⟧ :
        Permutation.OrbitQuotient rotation) := by
  have hrow : rowPortOrbitActiveRowEquiv code
      (⟦Sum.inr (⟨i, j⟩ : RowPort code.right)⟧) =
        Sum.inr ⟨i, hi⟩ := by
    simpa using rowPortOrbitActiveRowEquiv_inr code i j
  rw [← hrow]
  simp only [activeRowDartOrbitEquiv, Equiv.trans_apply,
    Equiv.symm_apply_apply, Permutation.orbitQuotientCongr_apply,
    portsDartEquiv_inr]

/-- Applying the canonical quotient equivalence to a row's seed
recovers its orbit after numeric dart transport. -/
theorem activeRowSeedEquiv_spec
    (code : RawCode) (rotation : Equiv.Perm (Dart code))
    (hrotation : RotationMatches code rotation)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (row : ActiveRowIndex code) :
    canonicalOrbitEquiv
        ((toMapCode code rotation).rotationPermutation
          (toMapCode_wellFormed code rotation))
        (activeRowSeedEquiv code rotation hrotation
          hleft hright row) =
      dartOrbitNumericEquiv code rotation
        (activeRowDartOrbitEquiv code rotation hrotation
          hleft hright row) := by
  change (canonicalOrbitEquiv
      ((toMapCode code rotation).rotationPermutation
        (toMapCode_wellFormed code rotation)))
      ((canonicalOrbitEquiv
        ((toMapCode code rotation).rotationPermutation
          (toMapCode_wellFormed code rotation))).symm
        (dartOrbitNumericEquiv code rotation
          (activeRowDartOrbitEquiv code rotation hrotation
            hleft hright row))) = _
  exact Equiv.apply_symm_apply _ _

/-- The seed equivalence sends a left port to the canonical orbit index of its dart. -/
theorem activeRowSeedEquiv_inl_port
    (code : RawCode) (rotation : Equiv.Perm (Dart code))
    (hrotation : RotationMatches code rotation)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (i : Fin code.left.length)
    (hi : 0 < (code.left.get i).ports.length)
    (j : Fin (code.left.get i).ports.length) :
    activeRowSeedEquiv code rotation hrotation hleft hright
        (Sum.inl ⟨i, hi⟩) =
      canonicalOrbitIndex
        ((toMapCode code rotation).rotationPermutation
          (toMapCode_wellFormed code rotation))
        (dartEquiv code (edgeAt code.left ⟨i, j⟩, false)) := by
  let p := (toMapCode code rotation).rotationPermutation
    (toMapCode_wellFormed code rotation)
  apply (canonicalOrbitEquiv p).injective
  rw [activeRowSeedEquiv_spec,
    activeRowDartOrbitEquiv_inl_port]
  change (⟦dartEquiv code
    (edgeAt code.left ⟨i, j⟩, false)⟧ :
      Permutation.OrbitQuotient p) = _
  exact (canonicalOrbitEquiv_apply_index _ _).symm

/-- The seed equivalence sends a right port to the canonical orbit index of its dart. -/
theorem activeRowSeedEquiv_inr_port
    (code : RawCode) (rotation : Equiv.Perm (Dart code))
    (hrotation : RotationMatches code rotation)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (i : Fin code.right.length)
    (hi : 0 < (code.right.get i).ports.length)
    (j : Fin (code.right.get i).ports.length) :
    activeRowSeedEquiv code rotation hrotation hleft hright
        (Sum.inr ⟨i, hi⟩) =
      canonicalOrbitIndex
        ((toMapCode code rotation).rotationPermutation
          (toMapCode_wellFormed code rotation))
        (dartEquiv code (edgeAt code.right ⟨i, j⟩, true)) := by
  let p := (toMapCode code rotation).rotationPermutation
    (toMapCode_wellFormed code rotation)
  apply (canonicalOrbitEquiv p).injective
  rw [activeRowSeedEquiv_spec,
    activeRowDartOrbitEquiv_inr_port]
  change (⟦dartEquiv code
    (edgeAt code.right ⟨i, j⟩, true)⟧ :
      Permutation.OrbitQuotient p) = _
  exact (canonicalOrbitEquiv_apply_index _ _).symm

/-- Every left row port occurs in its assigned canonical forward
rotation word, including rows whose data repeat elsewhere. -/
theorem leftPort_mem_canonicalOrbitWord
    (code : RawCode) (rotation : Equiv.Perm (Dart code))
    (hrotation : RotationMatches code rotation)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (i : Fin code.left.length)
    (hi : 0 < (code.left.get i).ports.length)
    (j : Fin (code.left.get i).ports.length) :
    let p := (toMapCode code rotation).rotationPermutation
      (toMapCode_wellFormed code rotation)
    dartEquiv code (edgeAt code.left ⟨i, j⟩, false) ∈
      MapCode.orbitPortList p
        ((canonicalOrbitSeeds p).get
          (activeRowSeedEquiv code rotation hrotation
            hleft hright (Sum.inl ⟨i, hi⟩))) := by
  exact mem_orbitPortList_of_canonicalOrbitIndex_eq
    _ _ _ (activeRowSeedEquiv_inl_port code rotation
      hrotation hleft hright i hi j).symm

/-- Every right row port occurs in its assigned canonical forward
rotation word. -/
theorem rightPort_mem_canonicalOrbitWord
    (code : RawCode) (rotation : Equiv.Perm (Dart code))
    (hrotation : RotationMatches code rotation)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (i : Fin code.right.length)
    (hi : 0 < (code.right.get i).ports.length)
    (j : Fin (code.right.get i).ports.length) :
    let p := (toMapCode code rotation).rotationPermutation
      (toMapCode_wellFormed code rotation)
    dartEquiv code (edgeAt code.right ⟨i, j⟩, true) ∈
      MapCode.orbitPortList p
        ((canonicalOrbitSeeds p).get
          (activeRowSeedEquiv code rotation hrotation
            hleft hright (Sum.inr ⟨i, hi⟩))) := by
  exact mem_orbitPortList_of_canonicalOrbitIndex_eq
    _ _ _ (activeRowSeedEquiv_inr_port code rotation
      hrotation hleft hright i hi j).symm

end SymPlGH.Bridge
