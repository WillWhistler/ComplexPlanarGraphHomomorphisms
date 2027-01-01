module

public import SymPlGH.Problem.BlackFace.BlackFacePhysicalShapeRows
public import SymPlGH.Problem.BlackFace.BlackFaceExteriorRawAgreement

/-!
# Exact raw encoding of the assembled checkerboard shape

The public writer's pairing, port, and exposed rows describe
the dependent shape on the same numbered physical flags.
Its owner scan therefore writes the same attachments and arities.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Diagram SymPlGH.Source SymPlGH.TwoSorted
open scoped Classical

variable (input : PlaneInput)
abbrev BlackFacePhysicalShapeEncoding.map := publicBlockFaceMap input
open BlackFacePhysicalShapeEncoding
variable (success : (numberedCheckerboardProgram.run (numericCheckerboardTables (map input))).1 = true)
variable (seed : PublicBlackDart input)

abbrev BlackFacePhysicalShapeEncoding.raw (s : PublicBlackDart input) := publicExteriorRawShapeProgram.run (input.toOrdinaryInput,s.val.val)
abbrev BlackFacePhysicalShapeEncoding.shape := publicCheckerboardShape input success seed
abbrev serial := RawShapeCode.ofShapeCode (shape input success seed)
abbrev BlackFacePhysicalShapeEncoding.number (s : PublicBlackDart input) := publicCheckerboardRawFlag input success s
abbrev printVertex := publicCheckerboardVertexIndex input success seed

private theorem oldPlane : (map input).IsPlanar :=
  let graph := input.toOrdinaryInput
  graph.val.computedMap_isPlanar (Classical.choose graph.property) (Classical.choose_spec graph.property)

private abbrev well := (oldPlane input).1
private abbrev face := (map input).facePermutation (well input)
private abbrev lengthAt (s : PublicBlackDart input) := (MapCode.orbitPortList (face input) s.val).length

attribute [local irreducible] publicExteriorRawShapeProgram MapCode.orbitPortList
attribute [local irreducible] publicCheckerboardSiteDarts

private theorem contour_lengths (s : PublicBlackDart input) :
    (raw input s).boundaryFlag.length = lengthAt input s :=
  (congrArg List.length (publicExteriorRaw_contourFlagRow input s.val)).trans (List.length_map _)

/-- Any original contour has the same numeric centre flags
whether exposed or kept as one unopened trace row. -/
theorem publicExteriorRaw_contourAgreement (s : PublicBlackDart input) :
    (raw input s).boundaryFlag =
      (publicCheckerboardCentreWord input success s).map (fun d => (number input success seed d).val) := by
  apply List.ext_getElem?
  intro i
  by_cases useful : i < lengthAt input s
  · have printed := publicCheckerboardRawContourAt_number input success s ⟨i,useful⟩
    change (raw input s).boundaryFlag[i]? = _ at printed
    refine printed.trans ?_
    rw [publicCheckerboardCentreWord,List.map_ofFn,List.getElem?_ofFn,dite_eq_left useful]
    rfl
  · have outside : (raw input s).boundaryFlag.length ≤ i := by rw [contour_lengths]; omega
    have tooFar : ((publicCheckerboardCentreWord input success s).map (fun d => (number input success seed d).val)).length ≤ i := by
      simpa only [List.length_map,publicCheckerboardCentreWord,List.length_ofFn] using Nat.le_of_not_gt useful
    rw [List.getElem?_eq_none outside,List.getElem?_eq_none tooFar]

private theorem signed_coupon_number (e : PublicNegativeEdge input success) (left : Bool) :
    (number input success seed (.inr (publicRetainedArm input success e left))).val =
      let rank := (publicNegativeEdgeRank input success e).val
      if left then 2*rank+1 else 2*((publicNegativeRoster input).length+rank)+1 := by
  change (publicCheckerboardFlagIndex input success (.inr (publicRetainedArm input success e left))).val = _
  rw [← publicCheckerboardWireChart_coupon input success e left,publicCheckerboardFlagIndex_atWire,
    publicCheckerboardWireNumber_arm]
  cases left <;> rfl

/-- Each internal row has the actual numbered physical word,
at the original site, signed-rank, or unopened contour address. -/
theorem publicExteriorRaw_physicalPortAgreement (v : PublicCheckerboardVertex input success seed) :
    (raw input seed).portFlag[(printVertex input success seed v).val]?.getD [] =
      (publicCheckerboardPhysicalPortRow input success seed v).map (fun d => (number input success seed d).val) := by
  rcases v with site | edge | row
  · rw [publicCheckerboardVertexIndex_site]
    exact publicExteriorRaw_sitePortRow input success seed site
  · rw [publicCheckerboardVertexIndex_coupon,publicExteriorRaw_signedCouponRow]
    change _ = [_,_]
    simp only [Option.getD_some,signed_coupon_number,ite_true,Bool.false_eq_true,ite_false]
  · rw [publicCheckerboardVertexIndex_trace]
    have present := publicExteriorRaw_unopenedPortRow input seed row
    have read := congrArg (fun o : Option (List ℕ) => o.getD []) present
    exact read.trans (publicExteriorRaw_contourAgreement input success seed (publicCheckerboardUnopenedSeed input seed row))

private theorem rowCount_ofData (data : ExteriorNumberedData) :
    (exteriorRawShape (checkerboardExteriorNumberedRowsProgram.run data)).portFlag.length =
      data.2.1.length + data.1.length + data.2.2.2.length := by
  rcases data with ⟨negative,sites,chosen,other⟩
  have read := congrArg (fun rows : ExteriorRawRows => rows.2.1.length)
    (checkerboardExteriorNumberedRowsProgram_exact negative sites chosen other)
  simpa only [exteriorRawShape,List.length_append,List.length_map,List.length_range,Nat.add_assoc] using read

private theorem portCount :
    (raw input seed).portFlag.length = (shape input success seed).vertexCount := by
  let data := publicExteriorNumberedDataProgram.run (input.toOrdinaryInput,seed.val.val)
  have output := congrArg (fun r : RawShapeCode => r.portFlag.length)
    (publicExteriorRawShapeProgram_exact input.toOrdinaryInput seed.val.val)
  have sites : data.2.1.length = input.toOrdinaryInput.val.vertices := by
    change (publicExteriorSiteRowsProgram.run input.toOrdinaryInput).length = _
    rw [publicExteriorSiteRowsProgram_exact,List.length_ofFn]
  have signed : data.1 = publicNegativeRoster input := by
    change numberedCheckerboardNegativeRosterProgram.run (publicExteriorMapTablesProgram.run input.toOrdinaryInput) = _
    rw [publicExteriorMapTablesProgram_exact]
  have contours := publicExteriorContoursProgram_exact input.toOrdinaryInput (well input) seed.val
  have projected : data.2.2 = publicExteriorContoursProgram.run (input.toOrdinaryInput,seed.val.val) := rfl
  have traced := congrArg (fun r : List ℕ × List (List ℕ) => r.2.length) (projected.trans contours)
  have closed := traced.trans (List.length_map _)
  refine output.trans ((rowCount_ofData data).trans ?_)
  calc
    _ = input.toOrdinaryInput.val.vertices + (publicNegativeRoster input).length +
        (otherBlackFaceRoots (map input) (well input) seed.val).length :=
      congrArg₂ Nat.add (congrArg₂ Nat.add sites (congrArg List.length signed)) closed
    _ = _ := Nat.add_assoc _ _ _

private theorem raw_pairing_at (code : ShapeCode) (i : Fin code.flag_count) :
    (RawShapeCode.ofShapeCode code).pairing[i.val]? = some (code.pairing i).val := by
  change ((List.ofFn code.pairing).map Fin.val)[i.val]? = _
  rw [List.getElem?_map,List.getElem?_ofFn,dite_eq_left i.isLt,Option.map_some]

private theorem pairingRows_eq_of_reads (written : RawShapeCode) (code : ShapeCode)
    (count : written.pairing.length = code.flag_count)
    (reads : ∀ f : Fin code.flag_count, written.pairing[f.val]? = some (code.pairing f).val) :
    written.pairing = (RawShapeCode.ofShapeCode code).pairing := by
  apply List.ext_getElem?
  intro i
  by_cases present : i < code.flag_count
  · exact (reads ⟨i,present⟩).trans (raw_pairing_at code ⟨i,present⟩).symm
  · have after := RawShapeCode.ofShapeCode_pairing_length code
    rw [List.getElem?_eq_none (count ▸ Nat.le_of_not_gt present),
      List.getElem?_eq_none (after ▸ Nat.le_of_not_gt present)]

private theorem pairingLength_ofRows (written : RawShapeCode) (r : ExteriorRawRows)
    (formed : written = exteriorRawShape r) : written.pairing.length = written.flag_count := by
  subst written
  rfl

private theorem pairing_rows_agree : (raw input seed).pairing = (serial input success seed).pairing := by
  have printed := publicExteriorRawShapeProgram_exact input.toOrdinaryInput seed.val.val
  have length : (raw input seed).pairing.length = (raw input seed).flag_count :=
    pairingLength_ofRows (raw input seed) _ printed
  have dimension : (raw input seed).flag_count = (shape input success seed).flag_count := rfl
  apply pairingRows_eq_of_reads (raw input seed) (shape input success seed) (length.trans dimension)
  intro f
  let geometry := publicCheckerboardNumberedMap input success seed
  let h := publicCheckerboardNumberedMap_wellFormed input success seed
  have paired := MapCode.pairingPermutation_apply geometry h f
  change (raw input seed).pairing[f.val]? = some ((geometry.pairingPermutation h f).val)
  exact (publicCheckerboardNumberedMap_pairingCell input success seed f).trans
    (congrArg (fun g : Fin geometry.dartCount => some g.val) paired.symm)

private theorem outer_rows_agree : (raw input seed).boundaryFlag = (serial input success seed).boundaryFlag := by
  have e := publicExteriorRaw_contourAgreement input success seed seed
  change _ = (List.ofFn (publicCheckerboardNumberedBoundaryRow input success seed).get).map Fin.val
  let wall := publicCheckerboardNumberedBoundaryRow input success seed
  have labels : wall.map Fin.val = (publicCheckerboardCentreWord input success seed).map
      (fun d => (number input success seed d).val) := List.map_map
  exact e.trans (labels.symm.trans (congrArg (List.map Fin.val) (List.ofFn_get wall).symm))

private theorem inner_rows_agree : (raw input seed).portFlag = (serial input success seed).portFlag := by
  apply List.ext_getElem?
  intro i
  by_cases present : i < (shape input success seed).vertexCount
  · let v : Fin (shape input success seed).vertexCount := ⟨i,present⟩
    let physical := (printVertex input success seed).symm v
    have vertex : printVertex input success seed physical = v := (printVertex input success seed).apply_symm_apply v
    have agreement := publicExteriorRaw_physicalPortAgreement input success seed physical
    have entry : (raw input seed).portFlag[i]?.getD [] =
        (publicCheckerboardNumberedPortRow input success seed v).map Fin.val :=
      (congrArg (fun n => (raw input seed).portFlag[n.val]?.getD []) vertex).symm.trans
        (agreement.trans List.map_map.symm)
    have presentRaw : i < (raw input seed).portFlag.length := (portCount input success seed).symm ▸ present
    have before : (raw input seed).portFlag[i]? = some ((publicCheckerboardNumberedPortRow input success seed v).map Fin.val) := by
      rw [List.getElem?_eq_getElem presentRaw,← entry,List.getElem?_eq_getElem presentRaw,Option.getD_some]
    refine before.trans ?_
    change _ = (List.ofFn (fun w => (List.ofFn (publicCheckerboardNumberedPortRow input success seed w).get).map Fin.val))[i]?
    rw [List.getElem?_ofFn,dite_eq_left present,List.ofFn_get]
  · have before := portCount input success seed
    have after := RawShapeCode.ofShapeCode_portFlag_length (shape input success seed)
    rw [List.getElem?_eq_none (before ▸ Nat.le_of_not_gt present),
      List.getElem?_eq_none (after ▸ Nat.le_of_not_gt present)]

private def literalRows (r : RawShapeCode) : ExteriorRawRows :=
  (r.pairing,(r.portFlag,r.boundaryFlag))

private theorem literalRows_eta (source : ExteriorRawRows) :
    exteriorRawShape (literalRows (exteriorRawShape source)) = exteriorRawShape source := rfl

private theorem literalRows_shape (code : ShapeCode) (wellFormed : code.WellFormed) (free : code.circles = 0) :
    exteriorRawShape (literalRows (RawShapeCode.ofShapeCode code)) = RawShapeCode.ofShapeCode code :=
  exteriorRawShapeProgram_agrees_ofShapeCode code wellFormed free

/-- The actual raw bit-program emits the dependent shape's
complete encoding, including every attachment and arity. -/
theorem publicExteriorRaw_eq_checkerboardShape :
    (raw input seed) = (serial input success seed) := by
  let original := checkerboardExteriorNumberedRowsProgram.run
    (publicExteriorNumberedDataProgram.run (input.toOrdinaryInput,seed.val.val))
  have parts : raw input seed = exteriorRawShape original :=
    publicExteriorRawShapeProgram_exact input.toOrdinaryInput seed.val.val
  have read : literalRows (raw input seed) = literalRows (serial input success seed) :=
    Prod.ext (pairing_rows_agree input success seed)
      (Prod.ext (inner_rows_agree input success seed) (outer_rows_agree input success seed))
  calc
    _ = exteriorRawShape original := parts
    _ = exteriorRawShape (literalRows (exteriorRawShape original)) := (literalRows_eta original).symm
    _ = exteriorRawShape (literalRows (raw input seed)) := congrArg (exteriorRawShape ∘ literalRows) parts.symm
    _ = exteriorRawShape (literalRows (serial input success seed)) := congrArg exteriorRawShape read
    _ = _ := literalRows_shape (shape input success seed) (publicCheckerboardShape_wellFormed input success seed) rfl

end SymPlGH.Record
