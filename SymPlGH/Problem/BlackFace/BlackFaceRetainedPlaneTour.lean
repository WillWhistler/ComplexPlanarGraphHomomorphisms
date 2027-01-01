module

public import SymPlGH.Problem.BlackFace.BlackFacePublicExteriorRaw
public import SymPlGH.Source.Map.MapFaceSpokeRetainedPlane
public import SymPlGH.Source.Map.MapForwardOrbitTour

/-!
# The retained public checkerboard skeleton and its centre tours

The signed selector uses each original edge occurrence, including
parallel edges. It deletes the positive positions while keeping
both spoke flags at every original black corner. The old numerical
dart and supplied label for every selected boundary slot are the
ones read along the retained centre's port tour.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.Permutation
open PlanarCounting.Statement SymPlGH.TwoSorted
open scoped Classical

variable (input : PlaneInput)

private abbrev publicGraph := input.toOrdinaryInput
abbrev BlackFaceRetainedPlaneTour.map := publicBlockFaceMap input
open BlackFaceRetainedPlaneTour

theorem source_planar : (map input).IsPlanar :=
  let old := publicGraph input
  old.val.computedMap_isPlanar (Classical.choose old.property) (Classical.choose_spec old.property)

abbrev numberedWell := (source_planar input).1
abbrev BlackFaceRetainedPlaneTour.face := (map input).facePermutation (numberedWell input)
abbrev BlackFaceRetainedPlaneTour.pair := (map input).pairingPermutation (numberedWell input)
private abbrev rotate := (map input).rotationPermutation (numberedWell input)
abbrev BlackFaceRetainedPlaneTour.colour := computedCheckerboardBit (map input)

variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (map input))).1 = true)

include success in
set_option maxHeartbeats 380000 in
theorem face_constant :
    ∀ d, colour input (face input d) = colour input d :=
  (computedCheckerboardBit_sound (map input) success).1

/-- The signed selector at an original dart. Both old ends of
each selected edge test the same original occurrence. -/
def publicSpokeNegative (d : Fin (map input).dartCount) : Bool :=
  computedPublicNegativeEdge input success (publicBlockFaceEdge input d)

/-- A dart and its mate have the same negative-spoke flag. -/
theorem publicSpokeNegative_stable (d : Fin (map input).dartCount) :
    publicSpokeNegative input success ((map input).pairing d) = publicSpokeNegative input success d := by
  unfold publicSpokeNegative publicBlockFaceEdge
  have edge := (publicDiscDartEdge_eq_iff (publicGraph input) ((map input).pairing d) d).mpr (Or.inr rfl)
  exact congrArg (computedPublicNegativeEdge input success ∘ input.val.edgeEquiv.symm) edge

/-- The retained physical carrier records both ends of each signed
edge and each black spoke by their original addresses. -/
abbrev PublicRetainedSpokeDart := RetainedSpokeDart (colour input) (publicSpokeNegative input success)

/-- The rotation of the retained spoke darts. -/
def publicRetainedSpokeRotation : Equiv.Perm (PublicRetainedSpokeDart input success) :=
  faceSpokeRetainedRotation (A := Fin (map input).dartCount) (colour input) (publicSpokeNegative input success)
    (face input) (face_constant input success) (pair input)

/-- The pairing of the retained spoke darts. -/
def publicRetainedSpokePair : Equiv.Perm (PublicRetainedSpokeDart input success) :=
  faceSpokeRetainedPair (A := Fin (map input).dartCount) (colour input) (publicSpokeNegative input success) (pair input)
    (publicSpokeNegative_stable input success)

/-- The exact retained skeleton is componentwise plane. This
Euler witness uses the original map's planar promise and the
computed checkerboard certificate. -/
theorem publicRetainedSpoke_euler :
    let R := publicRetainedSpokeRotation input success
    let Q := publicRetainedSpokePair input success
    (orbitCount R : ℤ) + orbitCount (R * Q) -
      (Fintype.card (PublicRetainedSpokeDart input success) / 2 : ℕ) =
      2 * ((eulerComponentSystem R Q).componentCount : ℤ) := by
  intro R Q
  let η := numberedWell input
  let old := map input
  have oldEuler := (source_planar input).2
  change old.eulerCharacteristic = 2 * (old.componentCount : ℤ) - 2 * ((0 : ℕ) : ℤ) at oldEuler
  rw [Nat.cast_zero,mul_zero,sub_zero] at oldEuler
  have count : (orbitCount (rotate input) : ℤ) + orbitCount (face input) -
      (Fintype.card (Fin old.dartCount) / 2 : ℕ) =
      2 * ((eulerComponentSystem (rotate input) (pair input)).componentCount : ℤ) := by
    rw [← old.vertexCount_eq_orbitCount η,← old.faceCount_eq_orbitCount η,Fintype.card_fin]
    change old.eulerCharacteristic = 2 * ((old.componentPermutationSystem η).componentCount : ℤ)
    rw [old.componentPermutationSystem_componentCount η]
    exact oldEuler
  have opposite (d : Fin old.dartCount) : colour input (pair input d) = !colour input d :=
    Bool.eq_not_of_ne ((computedCheckerboardBit_sound old success).2 d)
  have result := faceSpokeRetained_euler (colour input) (publicSpokeNegative input success) (face input)
    (face_constant input success) (pair input) (publicSpokeNegative_stable input success)
    (rotate input) η.2.1 rfl opposite η.2.2 count
  simp only [← card_orbitQuotient] at result
  simp only [← card_orbitQuotient,PublicRetainedSpokeDart,RetainedSpokeDart,Fintype.card_coe,R,Q]
  exact result

/-- Read an original occurrence from either new end of its spoke. -/
def publicSpokeOrigin (d : PublicRetainedSpokeDart input success) : Fin (map input).dartCount :=
  match d.val with
  | .inl d => d
  | .inr (corner,_) => corner.val

/-- The exact centre flag at the first selected original dart. -/
def publicRetainedSpokeStart (seed : PublicBlackDart input) : PublicRetainedSpokeDart input success :=
  retainedSpokeCentre (A := Fin (map input).dartCount) (colour input) (publicSpokeNegative input success) seed

/-- Every centre step reads the original black face order,
keeping the same old numerical dart even on repeated site visits. -/
theorem publicRetainedSpokeTour_origin (seed : PublicBlackDart input) (position : ℕ) :
    publicSpokeOrigin input success
      (((publicRetainedSpokeRotation input success).symm^[position])
        (publicRetainedSpokeStart input success seed)) =
    ((face input)^[position]) seed.val := by
  have path := faceSpokeRetainedRotation_centreTour (colour input) (publicSpokeNegative input success)
    (face input) (face_constant input success) (pair input) seed position
  have labelled := congrArg (publicSpokeOrigin input success) path
  refine labelled.trans ?_
  clear path labelled
  change (((colouredFaceTurn (colour input) (face input) (face_constant input success) true)^[position]) seed).val = _
  induction position with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact congrArg (face input) ih

end SymPlGH.Record
