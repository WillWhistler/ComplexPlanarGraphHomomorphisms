module

public import SymPlGH.Statement.Defs
public import SymPlGH.Source.CombinatorialComponents
/-!
# Challenge darts as an integrated combinatorial map

The challenge numbers left and right darts by `2 * edge + side`. This module
transports its rotation and flip to the foundation's finite table map,
including the empty edge set. Orbit and component counting are proved in a
separate bridge.
-/

@[expose] public section

namespace SymPlGH.Bridge
open SymPlGH.Statement
open SymPlGH.Source

/-- Rank order preserves the challenge's left/right dart numbering. -/
def dartEquiv (code : RawCode) : Dart code ≃ Fin (code.edgeCount * 2) :=
  (Equiv.prodCongr (Equiv.refl (Fin code.edgeCount)) finTwoEquiv.symm).trans
    finProdFinEquiv

/-- Transport a permutation along an equivalence. -/
def transportPerm {α β : Type} (e : α ≃ β)
    (p : Equiv.Perm α) : Equiv.Perm β :=
  (e.symm.trans p).trans e

/-- The same rotation and edge flip expressed as the integrated finite map. -/
def toMapCode (code : RawCode) (rotation : Equiv.Perm (Dart code)) :
    MapCode where
  dartCount := code.edgeCount * 2
  rotation := transportPerm (dartEquiv code) rotation
  pairing := transportPerm (dartEquiv code) (flipPerm code)

/-- The dart equivalence sends a dart to its rank. -/
theorem dartEquiv_rank (code : RawCode) (dart : Dart code) :
    (dartEquiv code dart).val = dartRank dart := by
  rcases dart with ⟨edge, side⟩
  cases side <;> simp [dartEquiv, dartRank, finProdFinEquiv, finTwoEquiv, Nat.add_comm]

/-- The rotation of the map of a code is the code rotation transported along the dart equivalence. -/
@[simp] theorem toMapCode_rotation (code : RawCode)
    (rotation : Equiv.Perm (Dart code)) (d : Fin (code.edgeCount * 2)) :
    (toMapCode code rotation).rotation d =
      dartEquiv code (rotation ((dartEquiv code).symm d)) := rfl

/-- The pairing of the map of a code flips the side of each dart. -/
@[simp] theorem toMapCode_pairing (code : RawCode)
    (rotation : Equiv.Perm (Dart code)) (d : Fin (code.edgeCount * 2)) :
    (toMapCode code rotation).pairing d =
      dartEquiv code (flipDart ((dartEquiv code).symm d)) := rfl

/-- The map code of a raw code with a rotation is well formed. -/
theorem toMapCode_wellFormed (code : RawCode)
    (rotation : Equiv.Perm (Dart code)) :
    (toMapCode code rotation).WellFormed := by
  refine ⟨(transportPerm (dartEquiv code) rotation).bijective, ?_, ?_⟩
  · intro d
    change dartEquiv code
      (flipPerm code ((dartEquiv code).symm
        (dartEquiv code (flipPerm code ((dartEquiv code).symm d))))) = d
    simpa [flipPerm, flipDart] using (dartEquiv code).apply_symm_apply d
  · intro d h
    have hflip : flipDart ((dartEquiv code).symm d) =
        (dartEquiv code).symm d := by
      apply (dartEquiv code).injective
      change dartEquiv code (flipDart ((dartEquiv code).symm d)) = d at h
      exact h.trans ((dartEquiv code).apply_symm_apply d).symm
    cases hd : (dartEquiv code).symm d with
    | mk edge side =>
      cases side <;> simp [hd, flipDart] at hflip

/-- The map of a code has two darts per edge. -/
@[simp] theorem toMapCode_dartCount (code : RawCode)
    (rotation : Equiv.Perm (Dart code)) :
    (toMapCode code rotation).dartCount = code.edgeCount * 2 := rfl

/-- The map code of a raw code has the code's edges. -/
@[simp] theorem toMapCode_edgeCount (code : RawCode)
    (rotation : Equiv.Perm (Dart code)) :
    (toMapCode code rotation).edgeCount = code.edgeCount := by
  simp [MapCode.edgeCount, toMapCode]

/-- The rotation of the map code is the given rotation, transported along the dart equivalence. -/
theorem toMapCode_rotation_dart (code : RawCode)
    (rotation : Equiv.Perm (Dart code)) (dart : Dart code) :
    (toMapCode code rotation).rotation (dartEquiv code dart) =
      dartEquiv code (rotation dart) := by
  simp

/-- The edge pairing of the map code swaps the two darts of each edge. -/
theorem toMapCode_pairing_dart (code : RawCode)
    (rotation : Equiv.Perm (Dart code)) (dart : Dart code) :
    (toMapCode code rotation).pairing (dartEquiv code dart) =
      dartEquiv code (flipDart dart) := by
  simp

/-- The face rotation of the map code sends the image of a dart to the image of the face
    permutation of the code at that dart. -/
theorem toMapCode_faceRotation_dart (code : RawCode)
    (rotation : Equiv.Perm (Dart code)) (dart : Dart code) :
    (toMapCode code rotation).faceRotation (dartEquiv code dart) =
      dartEquiv code (facePerm code rotation dart) := by
  simp [MapCode.faceRotation, facePerm, flipPerm, flipDart]

end SymPlGH.Bridge
