module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPSignedNandUnaryPrefix
public import SymPlGH.Bridge.MarkerLeafCanonicalPairing

/-!
# Crossing table of the signed-NAND unary-leaf map

The target incidence code numbers all binary scope ports first and all
unary ports afterward. Both its canonical map and the concrete marker
schedule flip the two darts of each numbered edge. This settles the
pairing half of the remaining map comparison without assuming a
rotation equality or a planar target.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Source
open SymPlGH.Problem.CSP
open PlanarHom.Complexity
open SymPlGH.GHStatement

/-- The accepted physical incidence map of the source-paid candidate
code. Its planarity is the remaining target, not part of this
definition. -/
noncomputable def caiFuSignedNandCandidateMap
    (input : CaiFuSignedNandPlanarSource) : MapCode :=
  physicalRawAcceptedIncidenceMap
    caiFuNandUnaryLanguage (mixedToBinaryUnaryRaw input.val)
    (mixedToBinaryUnaryRaw_wellFormed
      input.val input.property.1)
    (caiFuSignedNandCandidateRowsProgram.run input)
    (caiFuSignedNandCandidateRowsProgram_accepted input)

/-- The accepted map's complete pairing table is the canonical flip
table on precisely the printed binary-plus-unary scope IDs. -/
theorem caiFuSignedNandCandidateMap_pairing
    (input : CaiFuSignedNandPlanarSource) :
    (markerMapNumericTables
      (caiFuSignedNandCandidateMap input)).2 =
      edgeFlipTable
        (2 * input.val.edges.length + input.val.unaries.length) := by
  let g := input.val
  let code := mixedToBinaryUnaryRaw g
  let hwell := mixedToBinaryUnaryRaw_wellFormed
    g input.property.1
  let rows := caiFuSignedNandCandidateRowsProgram.run input
  let accepted := caiFuSignedNandCandidateRowsProgram_accepted input
  let valid := (physicalRawRotationValidityProgram_eq_true_iff_valid
    caiFuNandUnaryLanguage code hwell rows).mp accepted
  let numbering := physicalRawVariableRotationNumbering
    caiFuNandUnaryLanguage code hwell rows valid
  let raw := numbering.rawCode
    (code.denoteWeighted caiFuNandUnaryLanguage hwell)
  have hleft : ∀ edge : Fin raw.edgeCount,
      (sidePorts raw.left).count edge = 1 :=
    numbering.leftIncidence _
  have hflip :
      (markerMapNumericTables
        (toMapCode raw
          (canonicalRotation raw hleft
            (numbering.rightIncidence _)))).2 =
        edgeFlipTable raw.edgeCount := by
    have hpair := numericRawPairingTable_eq_toMapCode
      raw (canonicalRotation raw hleft
        (numbering.rightIncidence _)) hleft
    have hnumeric := numericRawPairingTable_eq_edgeFlipTable
      raw hleft
    exact hpair.symm.trans hnumeric
  have hedge : raw.edgeCount =
      2 * g.edges.length + g.unaries.length := by
    change
      (numbering.rawCode
        (code.denoteWeighted caiFuNandUnaryLanguage hwell)).edgeCount = _
    rw [← rawInstance_scopeEntryCount_eq_baseEdgeCount
      caiFuNandUnaryLanguage code hwell numbering]
    simpa [RawInstance.scopeEntryCount,
      RawInstance.scopeOccurrenceRow, code, g] using
      caiFuSignedNand_scopeOccurrenceRow_length g
  change (markerMapNumericTables
    (toMapCode raw
      (canonicalRotation raw hleft
        (numbering.rightIncidence _)))).2 = _
  rw [hflip, hedge]

/-- Once the binary subdivision base uses the public edge-flip
numbering, the complete target and scheduled-map crossing tables
agree. Isolated first unaries and attached later unaries have the same
new crossing pair, so no site-case split is needed. -/
theorem caiFuSignedNandCandidateMap_pairing_eq_schedule
    (input : CaiFuSignedNandPlanarSource)
    (base : MapCode)
    (hcount : base.dartCount = 4 * input.val.edges.length)
    (hpairing : (markerMapNumericTables base).2 =
      edgeFlipTable (2 * input.val.edges.length)) :
    (markerMapNumericTables
      (caiFuSignedNandCandidateMap input)).2 =
    (markerMapNumericTables
      ((caiFuSignedNandUnaryLeafSchedule
        input.val input.property.1).build
          input.val.unaries.length base)).2 := by
  have hhalf : base.dartCount / 2 =
      2 * input.val.edges.length := by omega
  have hbuilt := markerLeafSchedule_pairing_eq_edgeFlipTable
    (caiFuSignedNandUnaryLeafSchedule
      input.val input.property.1)
    base input.val.unaries.length
    (by simpa only [hhalf] using hpairing)
    (by omega)
  exact (caiFuSignedNandCandidateMap_pairing input).trans
    (by simpa only [hhalf] using hbuilt.symm)

/-- The same exact crossing table equality forces equality of public
dart counts, including the empty-source and isolated-unary cases. -/
theorem caiFuSignedNandCandidateMap_dartCount_eq_schedule
    (input : CaiFuSignedNandPlanarSource)
    (base : MapCode)
    (hcount : base.dartCount = 4 * input.val.edges.length)
    (hpairing : (markerMapNumericTables base).2 =
      edgeFlipTable (2 * input.val.edges.length)) :
    (caiFuSignedNandCandidateMap input).dartCount =
      ((caiFuSignedNandUnaryLeafSchedule
        input.val input.property.1).build
          input.val.unaries.length base).dartCount := by
  have htables := congrArg List.length
    (caiFuSignedNandCandidateMap_pairing_eq_schedule
      input base hcount hpairing)
  simpa only [markerMapNumericTables, List.length_ofFn] using htables

end SymPlGH.Bridge
