module

public import SymPlGH.Bridge.PlaneNumericPhaseSemantics
public import SymPlGH.Bridge.Challenge.ChallengeOrbit

/-!
# Correct numeric phase targets for actual face orbits

The numeric face producer numbers a face by its least physical dart.
This module connects that number to the proof-side quotient face and
then to the Koszul phase of its elementary boundary cut.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Core
open SymPlGH.Source
open SymPlGH.Source.Permutation
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Problem.Matching
open scoped Classical

/-- The least physical dart number of one proof-side face orbit. -/
noncomputable def rawFaceNumericId (code : RawCode)
    (rotation : Equiv.Perm (Dart code)) :
    OrbitQuotient (facePerm code rotation) →
      Fin (code.edgeCount * 2) :=
  Quotient.lift
    (fun dart => permutationOrbitId
      (transportPerm (dartEquiv code)
        (facePerm code rotation))
      (dartEquiv code dart))
    (by
      intro first second hsame
      apply (permutationOrbitId_eq_iff_sameCycle
        (transportPerm (dartEquiv code)
          (facePerm code rotation))
        (dartEquiv code first)
        (dartEquiv code second)).2
      exact (sameCycle_congr (dartEquiv code)
        (fun point => by simp [transportPerm])
        first second).1 hsame)

/-- The numeric identifier of the face of a dart is the face identifier of that dart in the map
    code. -/
@[simp] theorem rawFaceNumericId_mk
    (code : RawCode)
    (rotation : Equiv.Perm (Dart code))
    (dart : Dart code) :
    rawFaceNumericId code rotation
        (Quotient.mk _ dart) =
      mapFaceId (toMapCode code rotation)
        (dartEquiv code dart) := by
  simp [rawFaceNumericId, mapFaceId,
    toMapCode_faceRotation_eq_transport]

/-- Distinct proof-side faces have distinct least-dart IDs. -/
theorem rawFaceNumericId_injective
    (code : RawCode)
    (rotation : Equiv.Perm (Dart code)) :
    Function.Injective (rawFaceNumericId code rotation) := by
  intro first second heq
  induction first using Quotient.inductionOn with
  | _ first =>
    induction second using Quotient.inductionOn with
    | _ second =>
      apply Quotient.sound
      have hsame :=
        (permutationOrbitId_eq_iff_sameCycle
          (transportPerm (dartEquiv code)
            (facePerm code rotation))
          (dartEquiv code first)
          (dartEquiv code second)).1 heq
      exact (sameCycle_congr (dartEquiv code)
        (fun point => by simp [transportPerm])
        first second).2 hsame

/-- The numeric rotation lookup agrees with a certified left-shore
rotation at every physical edge. -/
theorem numericRawRotationAtLeft_eq_rotation
    (code : RawCode)
    (rotation : Equiv.Perm (Dart code))
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hrotation : RotationMatches code rotation)
    (edge : Fin code.edgeCount) :
    numericRawRotationAtSide false code.toNumeric edge.val =
      (dartEquiv code (rotation (edge, false))).val := by
  let position : RowPort code.left :=
    (sidePortEquiv code.left hleft).symm edge
  have hposition : edgeAt code.left position = edge :=
    (sidePortEquiv code.left hleft).apply_symm_apply edge
  have hlookup := numericPortLookup_rawRows
    code.left hleft position
  have hnext := numericNextPortEdge_rawRows
    code.left position
  have hrotate := rotation_left_port
    code rotation hrotation position
  rw [hposition, edgeAt_rotateRowPorts] at hrotate
  unfold numericRawRotationAtSide
  simp only [RawCode.toNumeric, Bool.false_eq_true,
    ite_false]
  rw [← hposition, hlookup, hnext]
  rw [hposition, hrotate]
  simp [dartEquiv_rank, dartRank]

/-- The analogous numeric lookup agrees with a certified right-shore
rotation. -/
theorem numericRawRotationAtRight_eq_rotation
    (code : RawCode)
    (rotation : Equiv.Perm (Dart code))
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (hrotation : RotationMatches code rotation)
    (edge : Fin code.edgeCount) :
    numericRawRotationAtSide true code.toNumeric edge.val =
      (dartEquiv code (rotation (edge, true))).val := by
  let position : RowPort code.right :=
    (sidePortEquiv code.right hright).symm edge
  have hposition : edgeAt code.right position = edge :=
    (sidePortEquiv code.right hright).apply_symm_apply edge
  have hlookup := numericPortLookup_rawRows
    code.right hright position
  have hnext := numericNextPortEdge_rawRows
    code.right position
  have hrotate := rotation_right_port
    code rotation hrotation position
  rw [hposition, edgeAt_rotateRowPorts] at hrotate
  unfold numericRawRotationAtSide
  simp only [RawCode.toNumeric, ite_true]
  rw [← hposition, hlookup, hnext]
  rw [hposition, hrotate]
  simp [dartEquiv_rank, dartRank]

/-- The full numeric rotation table is the successor table of the
certified proof-side rotation, in physical `2e+side` dart order. -/
theorem numericRawRotationTable_eq_toMapCode
    (code : RawCode)
    (rotation : Equiv.Perm (Dart code))
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (hrotation : RotationMatches code rotation) :
    numericRawRotationTable code.toNumeric =
      numericSuccessorTable
        (toMapCode code rotation).rotation := by
  unfold numericSuccessorTable
  change numericRawRotationTable code.toNumeric =
    List.ofFn (fun dart : Fin (code.edgeCount * 2) =>
      ((toMapCode code rotation).rotation dart).val)
  rw [List.ofFn_mul]
  unfold numericRawRotationTable
  rw [List.mapIdx_eq_ofFn]
  have hlen := numericRawPortTable_length code hleft
  rw [hlen]
  congr 1
  apply List.ofFn_inj.mpr
  funext edge
  change
    [numericRawRotationAtSide false code.toNumeric edge.val,
      numericRawRotationAtSide true code.toNumeric edge.val] =
    List.ofFn (fun side : Fin 2 =>
      ((toMapCode code rotation).rotation
        ⟨edge.val * 2 + side.val,
          by change edge.val * 2 + side.val < code.edgeCount * 2; omega⟩).val)
  simp only [List.ofFn_succ, List.ofFn_zero,
    numericRawRotationAtLeft_eq_rotation
      code rotation hleft hrotation edge,
    numericRawRotationAtRight_eq_rotation
      code rotation hright hrotation edge]
  simp only [List.cons.injEq, and_true]
  constructor
  · have hzero :
        (⟨edge.val * 2,
          by omega⟩ :
          Fin (code.edgeCount * 2)) =
        dartEquiv code (edge, false) := by
      apply Fin.ext
      simp [dartEquiv_rank, dartRank, Nat.mul_comm]
    simp [hzero]
  · have hone :
        (⟨edge.val * 2 + 1,
          by omega⟩ :
          Fin (code.edgeCount * 2)) =
        dartEquiv code (edge, true) := by
      apply Fin.ext
      simp [dartEquiv_rank, dartRank, Nat.mul_comm]
    simp [hone]

/-- The numeric crossing table is the proof-side edge flip in the
same physical dart order. -/
theorem numericRawPairingTable_eq_toMapCode
    (code : RawCode)
    (rotation : Equiv.Perm (Dart code))
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1) :
    numericRawPairingTable code.toNumeric =
      numericSuccessorTable
        (toMapCode code rotation).pairing := by
  unfold numericSuccessorTable
  change numericRawPairingTable code.toNumeric =
    List.ofFn (fun dart : Fin (code.edgeCount * 2) =>
      ((toMapCode code rotation).pairing dart).val)
  rw [List.ofFn_mul]
  unfold numericRawPairingTable
  rw [List.mapIdx_eq_ofFn]
  have hlen := numericRawPortTable_length code hleft
  rw [hlen]
  congr 1
  apply List.ofFn_inj.mpr
  funext edge
  change
    [2 * edge.val + 1, 2 * edge.val] =
    List.ofFn (fun side : Fin 2 =>
      ((toMapCode code rotation).pairing
        ⟨edge.val * 2 + side.val,
          by change edge.val * 2 + side.val < code.edgeCount * 2; omega⟩).val)
  simp only [List.ofFn_succ, List.ofFn_zero,
    List.cons.injEq, and_true]
  constructor
  · have hzero :
        (⟨edge.val * 2, by omega⟩ :
          Fin (code.edgeCount * 2)) =
        dartEquiv code (edge, false) := by
      apply Fin.ext
      simp [dartEquiv_rank, dartRank, Nat.mul_comm]
    simp [hzero,
      flipDart, dartEquiv_rank, dartRank]
  · have hone :
        (⟨edge.val * 2 + 1, by omega⟩ :
          Fin (code.edgeCount * 2)) =
        dartEquiv code (edge, true) := by
      apply Fin.ext
      simp [dartEquiv_rank, dartRank, Nat.mul_comm]
    simp [hone,
      flipDart, dartEquiv_rank, dartRank]

/-- Both numeric map tables are exactly those of any rotation matching
the ordered RawCode rows. The only resource hypotheses are unit edge
incidence on the two shores. -/
theorem numericRawMapTables_eq_toMapCode
    (code : RawCode)
    (rotation : Equiv.Perm (Dart code))
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (hrotation : RotationMatches code rotation) :
    (numericRawRotationTable code.toNumeric,
      numericRawPairingTable code.toNumeric) =
    (numericSuccessorTable
      (toMapCode code rotation).rotation,
     numericSuccessorTable
      (toMapCode code rotation).pairing) := by
  exact Prod.ext
    (numericRawRotationTable_eq_toMapCode
      code rotation hleft hright hrotation)
    (numericRawPairingTable_eq_toMapCode
      code rotation hleft)

end SymPlGH.Bridge
