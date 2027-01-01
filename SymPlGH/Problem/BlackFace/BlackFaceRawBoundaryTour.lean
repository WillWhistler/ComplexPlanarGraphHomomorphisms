module

public import SymPlGH.Problem.BlackFace.BlackFaceRawPhysicalReads

/-!
# The selected exterior boundary follows its geometric face tour

Every boundary flag is the true end of a spoke at the selected
original face. Its only numeric address is the address of that
physical spoke and endpoint bit, in the checked face order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Source.Permutation SymPlGH.Diagram
open SymPlGH.TwoSorted
open scoped Classical

variable (input : PlaneInput)
abbrev BlackFaceRawBoundaryTour.map := publicBlockFaceMap input
open BlackFaceRawBoundaryTour
abbrev BlackFaceRawBoundaryTour.colour := computedCheckerboardBit (map input)
variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (map input))).1 = true)

theorem BlackFaceRawBoundaryTour.oldPlane : (map input).IsPlanar :=
  let graph := input.toOrdinaryInput
  graph.val.computedMap_isPlanar (Classical.choose graph.property) (Classical.choose_spec graph.property)

abbrev BlackFaceRawBoundaryTour.well := (oldPlane input).1
abbrev BlackFaceRawBoundaryTour.face := (map input).facePermutation (well input)

theorem face_bit_const (m : MapCode) (wf : m.WellFormed)
    (ok : (numberedCheckerboardProgram.run (numericCheckerboardTables m)).1 = true) :
      ∀ d : Fin m.dartCount, computedCheckerboardBit m (m.facePermutation wf d) = computedCheckerboardBit m d :=
  (computedCheckerboardBit_sound m ok).1

abbrev BlackFaceRawBoundaryTour.turn :=
  colouredFaceTurn (colour input) (face input) (face_bit_const (map input) (well input) success) true

/-- The retained centre-side flag at this original face dart. -/
def publicCheckerboardCentreFlag (d : PublicBlackDart input) : PublicCheckerboardDart input success :=
  .inl (publicRetainedSpokeStart input success d)

/-- The flag index of the centre flag at a black dart `d` is `2 * (2 * n + d / 2) + 1`, with `n`
    the number of public negatives. -/
theorem publicCheckerboardCentreFlag_number (d : PublicBlackDart input) :
    (publicCheckerboardFlagIndex input success (publicCheckerboardCentreFlag input success d)).val =
      2*(2*(publicNegativeRoster input).length+d.val.val/2)+1 := by
  have flag : publicCheckerboardCentreFlag input success d =
      publicCheckerboardWireChart input success (.inr (publicBlackDartEquiv input success d),true) :=
    (publicCheckerboardWireChart_spoke input success d true).symm
  rw [flag,publicCheckerboardFlagIndex_atWire,publicCheckerboardWireNumber_spoke]
  rfl

/-- Applying the inverse rotation `step` times to the centre flag of a seed gives the centre flag
    of the seed turned `step` times. -/
theorem publicCheckerboardCentreFlag_tour (seed : PublicBlackDart input) (step : ℕ) :
    ((publicCheckerboardRotation input success).symm^[step]) (publicCheckerboardCentreFlag input success seed) =
      publicCheckerboardCentreFlag input success (((turn input success)^[step]) seed) := by
  have first := publicCheckerboard_centreTour input success seed step
  refine first.trans ?_
  apply congrArg Sum.inl
  exact faceSpokeRetainedRotation_centreTour (colour input) (publicSpokeNegative input success)
    (face input) (face_bit_const (map input) (well input) success) ((map input).pairingPermutation (well input)) seed step

private theorem coloured_reads (seed : PublicBlackDart input) (step : ℕ) :
    (((turn input success)^[step]) seed).val = ((face input)^[step]) seed.val := by
  induction step with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact congrArg (face input) ih

private def centreNumber (negative dart : ℕ) : ℕ := 2*(2*negative+dart/2)+1

private theorem rawBoundary_ofData (d : ExteriorNumberedData) :
    (exteriorRawShape (checkerboardExteriorNumberedRowsProgram.run d)).boundaryFlag =
      d.2.2.1.map (centreNumber d.1.length) := by
  rcases d with ⟨negative,sites,chosen,other⟩
  exact congrArg (fun rows : ExteriorRawRows => rows.2.2)
    (checkerboardExteriorNumberedRowsProgram_exact negative sites chosen other)

variable (seed : PublicBlackDart input)

abbrev BlackFaceRawBoundaryTour.raw := publicExteriorRawShapeProgram.run (input.toOrdinaryInput,seed.val.val)
abbrev BlackFaceRawBoundaryTour.chosen := MapCode.orbitPortList (face input) seed.val

attribute [local irreducible] MapCode.orbitPortList

/-- Exposing any original contour preserves its arithmetically
numbered word of centre-side flags. -/
theorem publicExteriorRaw_contourFlagRow (start : Fin (map input).dartCount) :
    (publicExteriorRawShapeProgram.run (input.toOrdinaryInput,start.val)).boundaryFlag =
      (MapCode.orbitPortList (face input) start).map
        (fun dart => 2*(2*(publicNegativeRoster input).length+dart.val/2)+1) := by
  let data := publicExteriorNumberedDataProgram.run (input.toOrdinaryInput,start.val)
  have signed : data.1 = publicNegativeRoster input := by
    change numberedCheckerboardNegativeRosterProgram.run (publicExteriorMapTablesProgram.run input.toOrdinaryInput) = _
    rw [publicExteriorMapTablesProgram_exact]
  have contours := publicExteriorContoursProgram_exact input.toOrdinaryInput (well input) start
  have reads : data.2.2 = publicExteriorContoursProgram.run (input.toOrdinaryInput,start.val) := rfl
  have contour := congrArg (fun r : List ℕ × List (List ℕ) => r.1) (reads.trans contours)
  have written := congrArg RawShapeCode.boundaryFlag
    (publicExteriorRawShapeProgram_exact input.toOrdinaryInput start.val)
  refine written.trans ((rawBoundary_ofData data).trans ?_)
  refine (congrArg₂ (fun s d : List ℕ => d.map (centreNumber s.length)) signed contour).trans ?_
  exact List.map_map

private theorem orbitPortList_at {n : ℕ} (r : Equiv.Perm (Fin n)) (d : Fin n)
    (i : Fin (MapCode.orbitPortList r d).length) :
    (MapCode.orbitPortList r d)[i.val]'i.isLt = (r^[i.val]) d := by
  have read := congrArg (fun l : List (Fin n) => l[i.val]?) (MapCode.orbitPortList_eq_range_iterate r d)
  have inside : i.val < (List.range (MapCode.orbitPortList r d).length).length := by
    simpa only [List.length_range] using i.isLt
  simpa only [List.getElem?_map,List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem inside,
    List.getElem_range,Option.map_some,Option.some.injEq] using read

/-- The writer's boundary flag at every slot is exactly the flag
at that slot in the selected centre's printed tour. -/
theorem publicExteriorRaw_boundaryFlag_at (i : Fin (chosen input seed).length) :
    (raw input seed).boundaryFlag[i.val]? =
      some (publicCheckerboardRawFlag input success seed
        (((publicCheckerboardRotation input success).symm^[i.val])
          (publicCheckerboardCentreFlag input success seed))).val := by
  have emitted := congrArg (fun ls : List ℕ => ls[i.val]?) (publicExteriorRaw_contourFlagRow input seed.val)
  have numbered := publicCheckerboardCentreFlag_number input success (((turn input success)^[i.val]) seed)
  have taken := orbitPortList_at (face input) seed.val i
  have value := coloured_reads input success seed i.val
  have identity := taken.trans value.symm
  refine emitted.trans ?_
  rw [List.getElem?_map,List.getElem?_eq_getElem i.isLt,Option.map_some,identity]
  refine (congrArg some numbered.symm).trans ?_
  have visited := publicCheckerboardCentreFlag_tour input success seed i.val
  change some (publicCheckerboardFlagIndex input success
      (publicCheckerboardCentreFlag input success (((turn input success)^[i.val]) seed))).val =
    some (publicCheckerboardFlagIndex input success
      (((publicCheckerboardRotation input success).symm^[i.val])
        (publicCheckerboardCentreFlag input success seed))).val
  exact congrArg (fun f : PublicCheckerboardDart input success =>
    some (publicCheckerboardFlagIndex input success f).val) visited.symm

end SymPlGH.Record
