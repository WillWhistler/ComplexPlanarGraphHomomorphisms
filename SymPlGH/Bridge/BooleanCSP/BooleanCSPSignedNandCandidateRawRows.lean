module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPSignedNandCandidateWord
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPhysicalMapPlanarityProgram

/-!
# Physical rows and edge count of the signed-NAND incidence RawCode

The source-paid printer's public numbered code has precisely the LR
plus unary cyclic variable rows, the row-major ordered constraint
ports, and one bipartite edge per flattened CSP scope occurrence.
These literal equalities identify the geometric object for the
remaining subdivision and leaf-planarity proof.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP
open PlanarHom.Complexity
open SymPlGH.GHStatement

private noncomputable def caiFuSignedNandCandidateNumbering
    (input : CaiFuSignedNandPlanarSource) :
    BooleanCSPIncidenceCodeOrder
      ((mixedToBinaryUnaryRaw input.val).denoteWeighted
        caiFuNandUnaryLanguage
        (mixedToBinaryUnaryRaw_wellFormed
          input.val input.property.1)) :=
  physicalRawVariableRotationNumbering
    caiFuNandUnaryLanguage
    (mixedToBinaryUnaryRaw input.val)
    (mixedToBinaryUnaryRaw_wellFormed
      input.val input.property.1)
    (caiFuSignedNandCandidateRowsProgram.run input)
    ((physicalRawRotationValidityProgram_eq_true_iff_valid
      caiFuNandUnaryLanguage
      (mixedToBinaryUnaryRaw input.val)
      (mixedToBinaryUnaryRaw_wellFormed
        input.val input.property.1)
      (caiFuSignedNandCandidateRowsProgram.run input)).mp
        (caiFuSignedNandCandidateRowsProgram_accepted input))

/-- The public RawCode has one edge for each original ordered CSP
scope entry: two per mixed graph edge and one per unary occurrence. -/
theorem caiFuSignedNandCandidateRawCode_edgeCount
    (palette : Palette ℚ 2)
    (input : CaiFuSignedNandPlanarSource) :
    (caiFuSignedNandCandidateRawCode palette input).edgeCount =
      2 * input.val.edges.length + input.val.unaries.length := by
  change
    ((caiFuSignedNandCandidateNumbering input).rawCode
      ((mixedToBinaryUnaryRaw input.val).denoteWeighted
        caiFuNandUnaryLanguage
        (mixedToBinaryUnaryRaw_wellFormed
          input.val input.property.1))).edgeCount = _
  rw [← rawInstance_scopeEntryCount_eq_baseEdgeCount
    caiFuNandUnaryLanguage
    (mixedToBinaryUnaryRaw input.val)
    (mixedToBinaryUnaryRaw_wellFormed
      input.val input.property.1)
    (caiFuSignedNandCandidateNumbering input)]
  simpa [RawInstance.scopeEntryCount,
    RawInstance.scopeOccurrenceRow] using
    caiFuSignedNand_scopeOccurrenceRow_length input.val

/-- The actual physical left rows of the public code are exactly
the computed LR binary order with all unary leaf IDs appended. -/
theorem caiFuSignedNandCandidateRawCode_leftRows
    (palette : Palette ℚ 2)
    (input : CaiFuSignedNandPlanarSource) :
    (caiFuSignedNandCandidateRawCode palette input).left.map
        (fun row => row.ports.map Fin.val) =
      caiFuSignedNandPlanarCandidateRows input.val := by
  let code := mixedToBinaryUnaryRaw input.val
  let hwell := mixedToBinaryUnaryRaw_wellFormed
    input.val input.property.1
  let rows := caiFuSignedNandCandidateRowsProgram.run input
  let valid := (physicalRawRotationValidityProgram_eq_true_iff_valid
    caiFuNandUnaryLanguage code hwell rows).mp
      (caiFuSignedNandCandidateRowsProgram_accepted input)
  let typed := valid.to_typed _ _ _ _
  change ((typed.numbering
    (code.denoteWeighted caiFuNandUnaryLanguage hwell)
    (rawInstanceCanonicalVariableIndex
      caiFuNandUnaryLanguage code hwell)
    (rawInstanceCanonicalOccurrenceIndex
      caiFuNandUnaryLanguage code hwell)
    rows
    (rawInstanceCanonicalConstraintIndex
      caiFuNandUnaryLanguage code hwell)).rawCode
        (code.denoteWeighted caiFuNandUnaryLanguage hwell)).left.map
          (fun row => row.ports.map Fin.val) = _
  rw [typed.numbering_leftNumericRows]
  exact caiFuSignedNandCandidateRowsProgram_run input

/-- Ordered right rows come directly from the two-port edge scopes
followed by one-port unary scopes; repeated variable names do not
coalesce their physical ports. -/
theorem caiFuSignedNandCandidateRawCode_rightRows
    (palette : Palette ℚ 2)
    (input : CaiFuSignedNandPlanarSource) :
    (caiFuSignedNandCandidateRawCode palette input).right.map
        (fun row => row.ports.map Fin.val) =
      (((mixedToBinaryUnaryRaw input.val).constraints.map
        (fun item => item.scope.length)).splitLengths
          (List.range
            (mixedToBinaryUnaryRaw input.val).scopeEntryCount)) := by
  let code := mixedToBinaryUnaryRaw input.val
  let hwell := mixedToBinaryUnaryRaw_wellFormed
    input.val input.property.1
  let numbering := caiFuSignedNandCandidateNumbering input
  have hright := rawInstanceRowMajorNumbering_constraintRows
    caiFuNandUnaryLanguage code hwell numbering
  have heq :
      ((rawInstanceRowMajorNumbering
        caiFuNandUnaryLanguage code hwell numbering).rawCode
          (code.denoteWeighted caiFuNandUnaryLanguage hwell)).right =
      (numbering.rawCode
        (code.denoteWeighted caiFuNandUnaryLanguage hwell)).right := rfl
  rw [heq] at hright
  exact hright.symm

/-- Erasing dependent Fin proofs gives the literal numeric table
printed by the standard-TM2 base code machine. -/
theorem caiFuSignedNandCandidateRawCode_toNumeric
    (palette : Palette ℚ 2)
    (input : CaiFuSignedNandPlanarSource) :
    (caiFuSignedNandCandidateRawCode palette input).toNumeric =
      physicalBooleanCSPBaseNumericProgram.run
        (mixedToBinaryUnaryRaw input.val,
          caiFuSignedNandPlanarCandidateRows input.val) := by
  let code := mixedToBinaryUnaryRaw input.val
  let hwell := mixedToBinaryUnaryRaw_wellFormed
    input.val input.property.1
  let problem := code.denoteWeighted caiFuNandUnaryLanguage hwell
  let numbering := caiFuSignedNandCandidateNumbering input
  let rows := caiFuSignedNandPlanarCandidateRows input.val
  have hmatch : PhysicalBooleanCSPBaseIncidence.Matches
      problem numbering (code, rows) := by
    refine ⟨?_, ?_, ?_⟩
    · exact rawInstance_scopeEntryCount_eq_baseEdgeCount
        caiFuNandUnaryLanguage code hwell numbering
    · exact (caiFuSignedNandCandidateRawCode_leftRows
        palette input).symm
    · exact (caiFuSignedNandCandidateRawCode_rightRows
        palette input).symm
  rcases hmatch with ⟨hedge, hleft, hright⟩
  simp only at hedge hleft hright
  symm
  rw [physicalBooleanCSPBaseNumericProgram_run]
  have hleftNumeric :
      rows.map (fun row => (0, row)) =
        (numbering.rawCode problem).left.map Row.toNumeric := by
    rw [hleft]
    simp only [BooleanCSPIncidenceCodeOrder.rawCode,
      List.map_ofFn]
    congr 1
  have hrightNumeric :
      ((code.constraints.map (fun item => item.scope.length)).splitLengths
        (List.range code.scopeEntryCount)).map
          (fun row => (0, row)) =
        (numbering.rawCode problem).right.map Row.toNumeric := by
    rw [hright]
    simp only [BooleanCSPIncidenceCodeOrder.rawCode,
      List.map_ofFn]
    congr 1
  change
    (code.scopeEntryCount,
      (rows.map (fun row => (0, row)),
        ((code.constraints.map (fun item => item.scope.length)).splitLengths
          (List.range code.scopeEntryCount)).map
            (fun row => (0, row)))) =
      (numbering.rawCode problem).toNumeric
  rw [hleftNumeric, hrightNumeric, hedge]
  rfl

end SymPlGH.Bridge
