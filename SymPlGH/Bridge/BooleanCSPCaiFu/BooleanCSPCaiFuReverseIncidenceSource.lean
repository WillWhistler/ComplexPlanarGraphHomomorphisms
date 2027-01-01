module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuReverseIncidenceProgram
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceSourceCriterion
public import SymPlGH.Statement.RawCodeArityPalette
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawRotationCoverageOfCompleteCode
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuUniformEQcRawSource

/-!
# Certified source boundary for reverse incidence extraction

The numeric CSP keeps the right signature labels. The auxiliary
incidence code keeps the exact rotation geometry and uses zero as
its geometry label on both shores. For a right-major complete plane
code, the full-incidence source criterion applies once the
physical variable-rotation checker accepts the extracted scopes.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP
open SymPlGH.Problem
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The incidence printer interprets row labels as geometry labels.
The actual right signature labels stay in the extracted CSP code. -/
def caiFuReverseGeometry (code : RawCode) : RawCode :=
  code.mapRowLabels (fun _ => 0) (fun _ => 0)

/-- The reverse geometry keeps the number of edges. -/
@[simp] theorem caiFuReverseGeometry_edgeCount (code : RawCode) :
    (caiFuReverseGeometry code).edgeCount = code.edgeCount := rfl

/-- The left rows of the reverse geometry are the left rows with label zero. -/
@[simp] theorem caiFuReverseGeometry_left (code : RawCode) :
    (caiFuReverseGeometry code).left =
      code.left.map (fun row => row.mapLabel fun _ => 0) := rfl

/-- The right rows of the reverse geometry are the right rows with label zero. -/
@[simp] theorem caiFuReverseGeometry_right (code : RawCode) :
    (caiFuReverseGeometry code).right =
      code.right.map (fun row => row.mapLabel fun _ => 0) := rfl

/-- Every edge occurs once among the left ports of the reverse geometry. -/
theorem caiFuReverseGeometry_leftOnce (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1) :
    ∀ edge : Fin (caiFuReverseGeometry code).edgeCount,
      (sidePorts (caiFuReverseGeometry code).left).count edge = 1 := by
  intro edge
  change (sidePorts (code.mapRowLabels
    (fun _ => 0) (fun _ => 0)).left).count edge = 1
  rw [RawCode.sidePorts_mapRowLabels_left]
  exact hleft edge

/-- Every edge occurs once among the right ports of the reverse geometry. -/
theorem caiFuReverseGeometry_rightOnce (code : RawCode)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1) :
    ∀ edge : Fin (caiFuReverseGeometry code).edgeCount,
      (sidePorts (caiFuReverseGeometry code).right).count edge = 1 := by
  intro edge
  change (sidePorts (code.mapRowLabels
    (fun _ => 0) (fun _ => 0)).right).count edge = 1
  rw [RawCode.sidePorts_mapRowLabels_right]
  exact hright edge

/-- The reverse geometry is plane. -/
theorem caiFuReverseGeometry_isPlane (code : RawCode)
    (hplane : code.IsPlane) :
    (caiFuReverseGeometry code).IsPlane :=
  code.isPlane_mapRowLabels _ _ hplane

/-- The extracted CSP's flat occurrence sequence follows the physical
right-shore port order, replacing each edge by its unique left owner. -/
theorem caiFuReverse_scopeOccurrenceRow (code : RawCode) :
    (caiFuReverseIncidence code.toNumeric).scopeOccurrenceRow =
      (sidePorts code.right).map fun edge =>
        ClosedSideLookupUniform.vertexLookup edge.val
          code.toNumeric.2.1 := by
  simp [RawInstance.scopeOccurrenceRow, caiFuReverseIncidence,
    RawCode.toNumeric, Row.toNumeric, sidePorts,
    List.flatMap_def, List.map_flatten,
    List.map_map, Function.comp_def]

/-- Every source left port reads back its own physical row index. -/
theorem caiFuReverseOwner_at_leftPort
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (position : RowPort code.left) :
    ClosedSideLookupUniform.vertexLookup
        (edgeAt code.left position).val code.toNumeric.2.1 =
      position.1.val := by
  rw [caiFuReverseOwner_eq_inverse code hleft]
  have h := (sidePortEquiv code.left hleft).symm_apply_apply position
  exact congrArg (fun point : RowPort code.left => point.1.val) h

/-- After right-major normalization, the extracted CSP's occurrence
row is indexed by the original numeric edge name. -/
theorem caiFuReverse_scopeOccurrenceRow_rightMajor
    (code : RawCode)
    (hmajor : (sidePorts code.right).map Fin.val =
      List.range code.edgeCount) :
    (caiFuReverseIncidence code.toNumeric).scopeOccurrenceRow =
      (List.range code.edgeCount).map fun edge =>
        ClosedSideLookupUniform.vertexLookup edge
          code.toNumeric.2.1 := by
  rw [caiFuReverse_scopeOccurrenceRow]
  have h := congrArg
    (List.map (fun edge =>
      ClosedSideLookupUniform.vertexLookup edge
        code.toNumeric.2.1)) hmajor
  simpa only [List.map_map, Function.comp_def] using h

/-- The fixed-copy incidence check accepts the variable rotations
already stored by a complete right-major Holant code. -/
theorem cai_fu_reverse_rotation_accepted
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hmajor : (sidePorts code.right).map Fin.val =
      List.range code.edgeCount) :
    physicalRawRotationValidityProgram.run
      (caiFuReverseIncidence code.toNumeric,
        code.left.map (fun row => row.ports.map Fin.val)) = true := by
  let source := caiFuReverseIncidence code.toNumeric
  let rows := code.left.map (fun row => row.ports.map Fin.val)
  have hscope : source.scopeOccurrenceRow =
      (List.range code.edgeCount).map fun edge =>
        ClosedSideLookupUniform.vertexLookup edge
          code.toNumeric.2.1 :=
    caiFuReverse_scopeOccurrenceRow_rightMajor code hmajor
  have hrows : rows.length = source.variableCount := by
    simp [rows, source, caiFuReverseIncidence, RawCode.toNumeric]
  have hsize : source.scopeOccurrenceRow.length = code.edgeCount := by
    rw [hscope]
    simp
  have hscan : ∀ triple ∈ nestedFramedPositions rows,
      source.scopeOccurrenceRow[triple.2.2]? = some triple.1 := by
    intro triple htriple
    rw [nestedFramedPositions] at htriple
    obtain ⟨entries, hentries, hentry⟩ := List.mem_flatten.mp htriple
    obtain ⟨i, hi, hentriesEq⟩ := List.mem_mapIdx.mp hentries
    subst entries
    obtain ⟨j, hj, htripleEq⟩ := List.mem_mapIdx.mp hentry
    subst triple
    rw [hscope]
    have hi' : i < code.left.length := by
      simpa [rows] using hi
    let row : Fin code.left.length := ⟨i, hi'⟩
    have hj' : j < (code.left.get row).ports.length := by
      simpa [rows, row, List.get_eq_getElem] using hj
    let position : RowPort code.left := ⟨row, ⟨j, hj'⟩⟩
    have hedge : rows[i][j] = (edgeAt code.left position).val := by
      simp [rows, row, position, edgeAt, List.get_eq_getElem]
    rw [hedge]
    have howner := caiFuReverseOwner_at_leftPort code hleft position
    simpa [position, row, List.getElem?_map,
      List.getElem?_range] using howner
  exact physicalRawRotationValidity_of_completeScan
    source code (by simpa only [rows, List.length_map] using hrows)
    hsize hleft hscan

/-- A complete right-major code with accepted extracted rotations is
an official fixed-language incidence source. The proof uses the same
ordered port lists; no new planar embedding is postulated. -/
theorem caiFuReverseIncidence_valid_of_rightMajor
    (P : Presentation 2) (code : RawCode)
    (hrightValid : ∀ row ∈ code.right,
      row.Valid P.palette.right)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (hmajor : (sidePorts code.right).map Fin.val =
      List.range code.edgeCount)
    (hplane : code.IsPlane)
    (haccepted : physicalRawRotationValidityProgram.run
      (caiFuReverseIncidence code.toNumeric,
        (caiFuReverseGeometry code).left.map
          (fun row => row.ports.map Fin.val)) = true) :
    RawPlanarIncidenceValid P
      (languageOfList P.palette.right)
      (caiFuReverseIncidence code.toNumeric,
        caiFuReverseGeometry code) := by
  let geometry := caiFuReverseGeometry code
  let source := caiFuReverseIncidence code.toNumeric
  have hwell : source.WellFormed
      (languageOfList P.palette.right).toIndexedArityFamily :=
    caiFuReverseIncidence_wellFormed P.palette.right code
      hrightValid hleft
  have hzeroLeft : ∀ row ∈ geometry.left, row.label = 0 := by
    intro row hrow
    obtain ⟨old, _, rfl⟩ := List.mem_map.mp hrow
    rfl
  have hzeroRight : ∀ row ∈ geometry.right, row.label = 0 := by
    intro row hrow
    obtain ⟨old, _, rfl⟩ := List.mem_map.mp hrow
    rfl
  have hmajor' : (sidePorts geometry.right).map Fin.val =
      List.range geometry.edgeCount := by
    change (sidePorts (code.mapRowLabels
      (fun _ => 0) (fun _ => 0)).right).map Fin.val =
        List.range code.edgeCount
    rw [RawCode.sidePorts_mapRowLabels_right]
    exact hmajor
  have harities :
      geometry.right.map (fun row => row.ports.length) =
        source.constraints.map (fun item => item.scope.length) := by
    simp [geometry, source, caiFuReverseGeometry,
      caiFuReverseIncidence, RawCode.toNumeric,
      RawCode.mapRowLabels, Row.mapLabel, Row.toNumeric,
      List.map_map, Function.comp_def]
  exact rawPlanarIncidenceValid_of_rightMajor
    P (languageOfList P.palette.right) source hwell geometry
    (caiFuReverseGeometry_leftOnce code hleft)
    (caiFuReverseGeometry_rightOnce code hright)
    hzeroLeft hzeroRight hmajor' harities haccepted
    (caiFuReverseGeometry_isPlane code hplane)

/-- All three physical rotation checks follow from the complete
right-major incidence word. The resulting source retains the right
signature labels in its CSP code and the exact planar geometry in its
auxiliary Holant code. -/
theorem caiFuReverseIncidence_valid
    (P : Presentation 2) (code : RawCode)
    (hrightValid : ∀ row ∈ code.right,
      row.Valid P.palette.right)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (hmajor : (sidePorts code.right).map Fin.val =
      List.range code.edgeCount)
    (hplane : code.IsPlane) :
    RawPlanarIncidenceValid P
      (languageOfList P.palette.right)
      (caiFuReverseIncidence code.toNumeric,
        caiFuReverseGeometry code) := by
  apply caiFuReverseIncidence_valid_of_rightMajor P code
    hrightValid hleft hright hmajor hplane
  have haccepted := cai_fu_reverse_rotation_accepted code hleft hmajor
  simpa [caiFuReverseGeometry, RawCode.mapRowLabels,
    Row.mapLabel, List.map_map, Function.comp_def] using haccepted

/-- The certified source boundary of reverse incidence extraction from a valid code. -/
noncomputable def caiFuReverseIncidenceSource
    (P : Presentation 2) (code : RawCode)
    (hrightValid : ∀ row ∈ code.right,
      row.Valid P.palette.right)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (hmajor : (sidePorts code.right).map Fin.val =
      List.range code.edgeCount)
    (hplane : code.IsPlane) :
    FixedLanguageRawPlanarIncidenceSource P
      (languageOfList P.palette.right) :=
  ⟨(caiFuReverseIncidence code.toNumeric,
      caiFuReverseGeometry code),
    caiFuReverseIncidence_valid P code hrightValid
      hleft hright hmajor hplane⟩

/-- A right-table replacement with the same label arities leaves the
physical incidence interpretation unchanged. The output's numeric
CSP constraints use the target presentation's right tables. -/
noncomputable def caiFuEQcRawReverseSourceFor
    (P : Presentation 2)
    (sourceRight : List (Statement.Signature P.K 2))
    (hshape : ∀ {edgeCount : ℕ} (row : Row edgeCount),
      row.Valid sourceRight → row.Valid P.palette.right)
    (input : CaiFuEQcRawSource sourceRight) :
    FixedLanguageRawPlanarIncidenceSource P
      (languageOfList P.palette.right) := by
  let raw := input.val
  let rename := rawCodeRightMajorPermutation raw
    input.property.rightOnce
  let major := raw.renameEdges rename
  have hvalid : ∀ row ∈ major.right,
      row.Valid P.palette.right := by
    intro row hrow
    change row ∈ raw.right.map (Row.mapEdges rename) at hrow
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hrow
    exact (Row.valid_mapEdges _ _ _).2
      (hshape old (input.property.rightValid old hold))
  have hcomplete := rawCodeComplete_renameEdges raw
    input.property.leftOnce input.property.rightOnce rename
  exact caiFuReverseIncidenceSource P major hvalid
    hcomplete.1 hcomplete.2
    (rawCodeRightMajor_rightPorts raw input.property.rightOnce)
    (rawCodeRightMajor_isPlane raw input.property.rightOnce
      input.property.plane)

/-- The reverse raw source of an instance is the reverse incidence and reverse geometry of the
    instance with its edges renamed into right-major order. -/
@[simp] theorem caiFuEQcRawReverseSourceFor_val
    (P : Presentation 2)
    (sourceRight : List (Statement.Signature P.K 2))
    (hshape : ∀ {edgeCount : ℕ} (row : Row edgeCount),
      row.Valid sourceRight → row.Valid P.palette.right)
    (input : CaiFuEQcRawSource sourceRight) :
    (caiFuEQcRawReverseSourceFor P sourceRight hshape input).val =
      let major := input.val.renameEdges
        (rawCodeRightMajorPermutation input.val
          input.property.rightOnce)
      (caiFuReverseIncidence major.toNumeric,
        caiFuReverseGeometry major) := rfl

/-- The unrestricted parity source prints its certified CSP incidence
interpretation with one source-paid TM2. The output's unary variable
count is paid by the physical left-row frames. -/
noncomputable def caiFuEQcRawReverseSourceForProgram
    (P : Presentation 2)
    (sourceRight : List (Statement.Signature P.K 2))
    (hshape : ∀ {edgeCount : ℕ} (row : Row edgeCount),
      row.Valid sourceRight → row.Valid P.palette.right) :
    Program (CaiFuEQcRawSource sourceRight)
      (FixedLanguageRawPlanarIncidenceSource P
        (languageOfList P.palette.right))
      (caiFuEQcRawSourceBitEncoding sourceRight)
      (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
        (languageOfList P.palette.right)) := by
  let numeric := caiFuReverseRightMajorPairNumericProgram
  let target := caiFuEQcRawReverseSourceFor P sourceRight hshape
  have hinput (input : CaiFuEQcRawSource sourceRight) :
      numericCodeBitEncoding.encode input.val.toNumeric =
        (caiFuEQcRawSourceBitEncoding
          sourceRight).encode input :=
    rawCode_toNumeric_encode input.val
  have houtput (input : CaiFuEQcRawSource sourceRight) :
      (prodBitEncoding RawInstance.complexityBitEncoding
        numericCodeBitEncoding).encode
          (numeric.run input.val.toNumeric) =
        (fixedLanguageRawPlanarIncidenceSourceBitEncoding P
          (languageOfList P.palette.right)).encode (target input) := by
    rw [caiFuReverseRightMajorPairNumericProgram_typed
      input.val input.property.rightOnce]
    let major := input.val.renameEdges
      (rawCodeRightMajorPermutation input.val
        input.property.rightOnce)
    change (prodBitEncoding RawInstance.complexityBitEncoding
        numericCodeBitEncoding).encode
          (caiFuReverseIncidence major.toNumeric,
            (caiFuReverseGeometry major).toNumeric) =
      (prodBitEncoding RawInstance.complexityBitEncoding
        rawCodeBitEncoding).encode
          (caiFuReverseIncidence major.toNumeric,
            caiFuReverseGeometry major)
    simp only [prodBitEncoding_encode]
    exact congrArg
      (fun bits => productFirstFrame
        (RawInstance.complexityBitEncoding.encode
          (caiFuReverseIncidence major.toNumeric)) ++ bits)
      (rawCode_toNumeric_encode (caiFuReverseGeometry major))
  refine {
    run := target
    outputSize := ?_
    polytime := ?_ }
  · exact PolynomialOutputSize.transport_encoding
      (fun input => input.val.toNumeric) target hinput houtput
      numeric.outputSize
  · exact PolytimeComputable.transport_encoding
      (fun input => input.val.toNumeric) target hinput houtput
      numeric.polytime

/-- The direct right-language case of the arity-preserving reverse
incidence interpretation. -/
noncomputable def caiFuEQcRawReverseSource
    (P : Presentation 2)
    (input : CaiFuEQcRawSource P.palette.right) :
    FixedLanguageRawPlanarIncidenceSource P
      (languageOfList P.palette.right) :=
  caiFuEQcRawReverseSourceFor P P.palette.right
    (fun _ hvalid => hvalid) input

/-- The reversed equality source is the reverse incidence and reverse geometry of the code with
    edges renamed into right-major order. -/
@[simp] theorem caiFuEQcRawReverseSource_val
    (P : Presentation 2)
    (input : CaiFuEQcRawSource P.palette.right) :
    (caiFuEQcRawReverseSource P input).val =
      let major := input.val.renameEdges
        (rawCodeRightMajorPermutation input.val
          input.property.rightOnce)
      (caiFuReverseIncidence major.toNumeric,
        caiFuReverseGeometry major) :=
  caiFuEQcRawReverseSourceFor_val P P.palette.right
    (fun _ hvalid => hvalid) input

end SymPlGH.Bridge
