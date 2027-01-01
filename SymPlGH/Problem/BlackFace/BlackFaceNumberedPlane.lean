module

public import SymPlGH.Problem.BlackFace.BlackFaceRawPhysicalReads
public import SymPlGH.Source.Map.MapNumberedPermutations

/-!
# The numbered plane map on the emitted checkerboard flags

The plane construction uses the original graph's certifying
rotations. The arithmetic flag chart transports the entire
closed skeleton to exactly the writer's finite flag carrier.
The boundary retains the single selected centre as its outer
vertex in this closed rotation map.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.TwoSorted
open scoped Classical

variable (input : PlaneInput)
variable (success : (numberedCheckerboardProgram.run
  (numericCheckerboardTables (publicBlockFaceMap input))).1 = true)
variable (seed : PublicBlackDart input)

abbrev BlackFaceNumberedPlane.number := publicCheckerboardRawFlag input success seed
open BlackFaceNumberedPlane
abbrev R_blackFaceNumberedPlane := publicCheckerboardRotation input success
abbrev BlackFaceNumberedPlane.Q := publicCheckerboardPair input success

/-- The old-coordinate plane rotations numbered by the arithmetic
flag indices of the actual writer output. -/
@[reducible]
def publicCheckerboardNumberedMap : MapCode :=
  MapCode.ofNumberedPermutations (number input success seed) (R_blackFaceNumberedPlane input success) (Q input success)

abbrev BlackFaceNumberedPlane.out := publicCheckerboardNumberedMap input success seed

attribute [local irreducible] publicExteriorRawShapeProgram publicCheckerboardRawFlag

/-- The numbered checkerboard map is well formed. -/
theorem publicCheckerboardNumberedMap_wellFormed : (out input success seed).WellFormed :=
  MapCode.ofNumberedPermutations_wellFormed (number input success seed) (R_blackFaceNumberedPlane input success) (Q input success)
    (publicCheckerboardPair_involutive input success) (publicCheckerboardPair_fixedFree input success)

/-- The inverse rotation of the numbered checkerboard map sends the number of a dart to the number
    of its inverse ribbon rotation. -/
theorem publicCheckerboardNumberedMap_inverse (d : PublicCheckerboardDart input success) :
    ((out input success seed).rotationPermutation (publicCheckerboardNumberedMap_wellFormed input success seed)).symm
      (number input success seed d) = number input success seed ((R_blackFaceNumberedPlane input success).symm d) :=
  MapCode.ofNumberedPermutations_inverse (number input success seed) (R_blackFaceNumberedPlane input success) (Q input success)
    (publicCheckerboardNumberedMap_wellFormed input success seed) d

/-- The emitted raw pairing table is literally the checked
plane map's pairing, at every available flag. -/
theorem publicCheckerboardNumberedMap_pairingCell (f : Fin (out input success seed).dartCount) :
    (publicExteriorRawShapeProgram.run (input.toOrdinaryInput,seed.val.val)).pairing[f.val]? =
      some ((out input success seed).pairing f).val := by
  let chart := number input success seed
  let d := chart.symm f
  have named : chart d = f := chart.apply_symm_apply f
  have emitted := publicExteriorRaw_pairing_at input success seed d
  have paired := MapCode.ofNumberedPermutations_pairing (number input success seed) (R_blackFaceNumberedPlane input success) (Q input success) d
  have atInput := congrArg (fun (g : Fin (out input success seed).dartCount) =>
    (publicExteriorRawShapeProgram.run (input.toOrdinaryInput,seed.val.val)).pairing[g.val]?) named.symm
  have atOutput := congrArg (fun (g : Fin (out input success seed).dartCount) =>
    some ((out input success seed).pairing g).val) named
  exact atInput.trans (emitted.trans ((congrArg (fun g => some g.val) paired.symm).trans atOutput))

end SymPlGH.Record
