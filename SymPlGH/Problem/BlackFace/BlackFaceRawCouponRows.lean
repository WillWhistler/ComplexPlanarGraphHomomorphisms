module

public import SymPlGH.Problem.BlackFace.BlackFaceRawBoundaryTour

/-!
# The exterior's signed and unopened vertex rows

After the original site rows, the signed coupons use one compact
rank each. The unopened black contours use the same physical
port orders as those contours would have when selected.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.Source SymPlGH.Diagram SymPlGH.TwoSorted
open scoped Classical

variable (input : PlaneInput)
abbrev BlackFaceRawCouponRows.map := publicBlockFaceMap input
open BlackFaceRawCouponRows

theorem BlackFaceRawCouponRows.oldPlane : (map input).IsPlanar :=
  let graph := input.toOrdinaryInput
  graph.val.computedMap_isPlanar (Classical.choose graph.property) (Classical.choose_spec graph.property)

abbrev BlackFaceRawCouponRows.well := (oldPlane input).1
abbrev BlackFaceRawCouponRows.other (d : Fin (map input).dartCount) := otherBlackFaceRoots (map input) (well input) d
abbrev BlackFaceRawCouponRows.raw (d : Fin (map input).dartCount) :=
  publicExteriorRawShapeProgram.run (input.toOrdinaryInput,d.val)
abbrev BlackFaceRawCouponRows.roster := publicNegativeRoster input

attribute [local irreducible] MapCode.orbitPortList otherBlackFaceRoots

private def signedCouponNumbers (count rank : ℕ) : List ℕ := [2*rank+1,2*(count+rank)+1]

private def otherCentreNumbers (count : ℕ) (row : List ℕ) : List ℕ :=
  row.map (fun d => 2*(2*count+d/2)+1)

private theorem rawPortBands_ofData (d : ExteriorNumberedData) :
    (exteriorRawShape (checkerboardExteriorNumberedRowsProgram.run d)).portFlag =
      (d.2.1.map (List.map Prod.fst) ++
        ((List.range d.1.length).map (signedCouponNumbers d.1.length))) ++
        (d.2.2.2.map (otherCentreNumbers d.1.length)) := by
  rcases d with ⟨negative,sites,chosen,unopened⟩
  have written := congrArg (fun x : ExteriorRawRows => x.2.1)
    (checkerboardExteriorNumberedRowsProgram_exact negative sites chosen unopened)
  exact written.trans (List.append_assoc _ _ _).symm

private theorem raw_port_bands (start : Fin (map input).dartCount) :
    (raw input start).portFlag =
      (((publicExteriorSiteRowsProgram.run input.toOrdinaryInput).map (List.map Prod.fst)) ++
        ((List.range (roster input).length).map (signedCouponNumbers (roster input).length))) ++
        (other input start).map (fun d => (raw input d).boundaryFlag) := by
  let data := publicExteriorNumberedDataProgram.run (input.toOrdinaryInput,start.val)
  have signed : data.1 = roster input := by
    change numberedCheckerboardNegativeRosterProgram.run (publicExteriorMapTablesProgram.run input.toOrdinaryInput) = _
    rw [publicExteriorMapTablesProgram_exact]
  have sites : data.2.1 = publicExteriorSiteRowsProgram.run input.toOrdinaryInput := rfl
  have contours := publicExteriorContoursProgram_exact input.toOrdinaryInput (well input) start
  have read : data.2.2 = publicExteriorContoursProgram.run (input.toOrdinaryInput,start.val) := rfl
  have suffix := congrArg (fun r : List ℕ × List (List ℕ) => r.2) (read.trans contours)
  have written := congrArg RawShapeCode.portFlag (publicExteriorRawShapeProgram_exact input.toOrdinaryInput start.val)
  refine written.trans ((rawPortBands_ofData data).trans ?_)
  have prefixEq := congrArg₂ (fun (ss : List (List ExteriorSiteFlag)) (rr : List ℕ) =>
    (ss.map (List.map Prod.fst)) ++ ((List.range rr.length).map (signedCouponNumbers rr.length))) sites signed
  have suffixEq := congrArg₂ (fun (unopened : List (List ℕ)) (rr : List ℕ) =>
    unopened.map (otherCentreNumbers rr.length)) suffix signed
  refine congrArg₂ List.append prefixEq (suffixEq.trans ?_)
  refine List.map_map.trans ?_
  apply List.map_congr_left
  intro d _
  exact List.map_map.trans (publicExteriorRaw_contourFlagRow input d).symm

private theorem site_band_length :
    (publicExteriorSiteRowsProgram.run input.toOrdinaryInput).length = input.toOrdinaryInput.val.vertices := by
  rw [publicExteriorSiteRowsProgram_exact,List.length_ofFn]

/-- The internal rows beyond the signed roster store the
actual unopened original contours, at their original roots. -/
theorem publicExteriorRaw_unopenedRows (start : Fin (map input).dartCount) :
    (raw input start).portFlag.drop (input.toOrdinaryInput.val.vertices + (roster input).length) =
      (other input start).map (fun d => (raw input d).boundaryFlag) := by
  have written := raw_port_bands input start
  let n := input.toOrdinaryInput.val.vertices + (roster input).length
  refine (congrArg (List.drop n) written).trans (List.drop_left' ?_)
  simp only [List.length_append,List.length_map,site_band_length,List.length_range,n]

/-- The literal width-two row at a signed edge uses its own
negative-edge rank and the two opposite coupon flags. -/
theorem publicExteriorRaw_signedCouponRow (start : Fin (map input).dartCount) (rank : Fin (roster input).length) :
    (raw input start).portFlag[input.toOrdinaryInput.val.vertices+rank.val]? =
      some [2*rank.val+1,2*((roster input).length+rank.val)+1] := by
  let n := input.toOrdinaryInput.val.vertices
  have written := congrArg (fun rows : List (List ℕ) => rows[n+rank.val]?) (raw_port_bands input start)
  refine written.trans ?_
  rw [List.getElem?_append_left, List.getElem?_append_right]
  · have inRange : rank.val < (List.range (roster input).length).length :=
      List.length_range.symm ▸ rank.isLt
    simp only [List.length_map,site_band_length,Nat.add_sub_cancel_left,List.getElem?_map,n]
    rw [List.getElem?_eq_getElem inRange,List.getElem_range]
    rfl
  · rw [List.length_map,site_band_length]
    omega
  · simp only [List.length_append,List.length_map,site_band_length,List.length_range]
    exact Nat.add_lt_add_left rank.isLt n

variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (map input))).1 = true)
variable (seed : PublicBlackDart input)

end SymPlGH.Record
