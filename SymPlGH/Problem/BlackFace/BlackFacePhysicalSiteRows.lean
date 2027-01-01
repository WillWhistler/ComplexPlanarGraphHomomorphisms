module

public import SymPlGH.Problem.BlackFace.BlackFaceRawFlagIndex
public import SymPlGH.Problem.BlackFace.BlackFacePrintedSiteOrder

/-!
# Read the public site rows from the physical flags

Each original site occurrence emits its retained signed arm and
then its black face spoke, when those flags exist. These are the
literal numeric flags emitted by the shape writer, in each of
the two original inverse rotation orders.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.TwoSorted

variable (input : PlaneInput)
abbrev BlackFacePhysicalSiteRows.map := publicBlockFaceMap input
open BlackFacePhysicalSiteRows
abbrev BlackFacePhysicalSiteRows.colour := computedCheckerboardBit (map input)
variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (map input))).1 = true)

abbrev BlackFacePhysicalSiteRows.signed := publicSpokeNegative input success
private abbrev roster := publicNegativeRoster input

/-- The old site flag at a retained signed occurrence. -/
def publicCheckerboardSiteArm (d : Fin (map input).dartCount) (negative : signed input success d = true) :
    PublicCheckerboardDart input success :=
  .inl ⟨.inl d,(mem_faceSpokeRetained_old (colour input) (signed input success) d).mpr negative⟩

/-- The site side of the black spoke attached at this old corner. -/
def publicCheckerboardSiteSpoke (d : PublicBlackDart input) : PublicCheckerboardDart input success :=
  .inl (publicRetainedSpokeFlag input success d false)

/-- The flag index of the site arm at a negative dart is the number of the checkerboard arm at that
    dart. -/
theorem publicCheckerboardSiteArm_number (d : Fin (map input).dartCount)
    (negative : signed input success d = true) :
    (publicCheckerboardFlagIndex input success (publicCheckerboardSiteArm input success d negative)).val =
      (checkerboardArmAt input d).1 := by
  obtain ⟨⟨e,left⟩,rfl⟩ := (publicOldDartChart input).surjective d
  change (publicCheckerboardFlagIndex input success
      (publicCheckerboardSiteArm input success (publicBlockEdgeDart input e left) negative)).val =
    (checkerboardArmAt input (publicBlockEdgeDart input e left)).1
  change publicSpokeNegative input success (publicBlockEdgeDart input e left) = true at negative
  have chosen := negative
  rw [publicSpokeNegative,publicBlockFaceEdge_edgeDart] at chosen
  let edge : PublicNegativeEdge input success := ⟨e,chosen⟩
  have flag : publicCheckerboardSiteArm input success (publicBlockEdgeDart input e left) negative =
        publicCheckerboardWireChart input success (.inl (edge,left),false) := rfl
  rw [flag,publicCheckerboardFlagIndex_atWire,publicCheckerboardWireNumber_arm]
  change 2 * (if left then (roster input).idxOf e.val else
      (roster input).length + (roster input).idxOf e.val) + 0 =
      (checkerboardArmAt input (publicBlockEdgeDart input e left)).1
  have div : (publicBlockEdgeDart input e left).val / 2 = e.val := by
    change (publicBlockFaceEdge input (publicBlockEdgeDart input e left)).val = e.val
    rw [publicBlockFaceEdge_edgeDart]
  dsimp only [checkerboardArmAt]
  rw [div,publicBlockEdgeDart_val,Nat.add_zero]
  cases left <;> simp

/-- The flag index of the site spoke at a black dart is the number of the checkerboard leaf at that
    dart. -/
theorem publicCheckerboardSiteSpoke_number (d : PublicBlackDart input) :
    (publicCheckerboardFlagIndex input success (publicCheckerboardSiteSpoke input success d)).val =
      (checkerboardLeafAt input d.val).1 := by
  unfold publicCheckerboardSiteSpoke
  rw [← publicCheckerboardWireChart_spoke input success d false, publicCheckerboardFlagIndex_atWire,
    publicCheckerboardWireNumber_spoke]
  rfl

/-- Each site contribution is the retained original arm followed
by the inserted spoke at that physical corner. -/
def publicCheckerboardSiteAt (d : Fin (map input).dartCount) : List (PublicCheckerboardDart input success) :=
  (if negative : signed input success d = true then [publicCheckerboardSiteArm input success d negative] else []) ++
    (if black : colour input d = true then [publicCheckerboardSiteSpoke input success ⟨d,black⟩] else [])

abbrev BlackFacePhysicalSiteRows.data := numberedExteriorSiteDataProgram.run (numericCheckerboardTables (map input))

/-- The flag numbers of a public site row are the flags of the exterior site row at that dart. -/
theorem publicCheckerboardSiteAt_number (d : Fin (map input).dartCount) :
    (publicCheckerboardSiteAt input success d).map
        (fun f => (publicCheckerboardFlagIndex input success f).val) =
      (checkerboardExteriorSiteFlagsAt (data input) d.val).map Prod.fst := by
  obtain ⟨⟨e,left⟩,rfl⟩ := (publicOldDartChart input).surjective d
  let dart := publicBlockEdgeDart input e left
  have proper : signed input success dart = computedPublicNegativeEdge input success e := by
    change computedPublicNegativeEdge input success (publicBlockFaceEdge input (publicBlockEdgeDart input e left)) = _
    rw [publicBlockFaceEdge_edgeDart]
  have read := checkerboardExteriorSiteFlagsAt_publicEdge input success e left
  change checkerboardExteriorSiteFlagsAt (data input) dart.val = _ at read
  change (publicCheckerboardSiteAt input success dart).map _ =
      (checkerboardExteriorSiteFlagsAt (data input) dart.val).map Prod.fst
  rw [read]
  have splitDart : dart.val / 2 = e.val := by
    change (publicBlockFaceEdge input dart).val = e.val
    rw [publicBlockFaceEdge_edgeDart]
  have direction : (dart.val % 2 = 1) ↔ left = true := by
    cases left <;> simp [dart]
  unfold publicCheckerboardSiteAt
  rw [List.map_append,List.map_append]
  apply congrArg₂ List.append
  · by_cases arm : signed input success dart = true
    · have selected := proper.symm.trans arm
      simp only [dite_eq_left arm,selected,ite_true,List.map_singleton,publicCheckerboardSiteArm_number]
      simp only [checkerboardArmAt,splitDart,direction]
    · have rejected : ¬ computedPublicNegativeEdge input success e = true := proper ▸ arm
      simp only [dite_eq_right arm,ite_eq_right rejected,List.map_nil]
  · by_cases leaf : colour input dart = true
    · rw [dite_eq_left leaf,ite_eq_left (show colour input (publicBlockEdgeDart input e left) = true from leaf)]
      simp only [List.map_singleton,publicCheckerboardSiteSpoke_number,checkerboardLeafAt,splitDart]
    · rw [dite_eq_right leaf,ite_eq_right (show ¬ colour input (publicBlockEdgeDart input e left) = true from leaf)]
      rfl

/-- Physical site rows in the original public host order. -/
def publicCheckerboardSiteDarts (v : PublicExteriorSite input) : List (PublicCheckerboardDart input success) :=
  (checkerboardOriginalSiteRow input v).flatMap (publicCheckerboardSiteAt input success)

/-- The flag indices of the darts of site `v` are the first components of the printed site row of
    `v`. -/
theorem publicCheckerboardSiteDarts_number (v : PublicExteriorSite input) :
    (publicCheckerboardSiteDarts input success v).map
        (fun f => (publicCheckerboardFlagIndex input success f).val) =
      (checkerboardPrintedSiteRow input v).map Prod.fst := by
  rw [publicCheckerboardSiteDarts,checkerboardPrintedSiteRow_exact,List.map_flatMap,List.map_flatMap]
  exact List.flatMap_congr (fun d _ => publicCheckerboardSiteAt_number input success d)

end SymPlGH.Record
