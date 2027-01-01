module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPhysicalCheckedPlanarIncidenceInput
public import SymPlGH.Bridge.Numeric.NumericMapPlanarityCriterionProgram
public import SymPlGH.Bridge.PlaneNumericFacePhaseCorrect

/-!
# Source-paid planarity test for physical Boolean CSP rotations

The input is the numeric CSP code and one cyclic occurrence-ID row per
variable. After the source-paid incidence checker accepts a checked CSP,
the base-code printer, numeric map tables, and planar Euler checker
decide exactly whether the supplied rotations form a planar map. This
does not construct rotation rows from a bare CSP instance.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Source
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Algorithm.Pfaffian

abbrev N_booleanCSPPhysicalMapPlanarityProgram := natBitEncoding
abbrev BooleanCSPPhysicalMapPlanarityProgram.LN := listBitEncoding N_booleanCSPPhysicalMapPlanarityProgram
open BooleanCSPPhysicalMapPlanarityProgram
abbrev BooleanCSPPhysicalMapPlanarityProgram.LNN := listBitEncoding LN
abbrev BooleanCSPPhysicalMapPlanarityProgram.Physical :=
  prodBitEncoding RawInstance.complexityBitEncoding LNN

/-- Standard TM2 computing the planar Euler test from the physical
numeric CSP and cyclic variable rows. The Boolean program is total on
malformed inputs; exact planarity needs the checked-source premises
below. -/
noncomputable def physicalRawMapPlanarityProgram :
    Program (RawInstance × List (List ℕ)) Bool
      Physical boolBitEncoding :=
  numericMapPlanarEulerProgram.comp
    (numericRawMapTablesProgram.comp
      physicalBooleanCSPBaseNumericProgram)

/-- The planarity program checks the Euler formula for the map tables of the code. -/
@[simp] theorem physicalRawMapPlanarityProgram_run
    (code : RawInstance) (rows : List (List ℕ)) :
    physicalRawMapPlanarityProgram.run (code, rows) =
      numericMapPlanarEulerProgram.run
        ((numericRawMapTablesProgram.comp
          physicalBooleanCSPBaseNumericProgram).run
            (code, rows)) := by
  simp only [physicalRawMapPlanarityProgram, Program.comp_run]

private theorem physicalRawBaseNumeric_exact_accepted
    {K : Type} [CommSemiring K]
    (language : WeightedLanguage K 2)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (rows : List (List ℕ))
    (haccepted : physicalRawRotationValidityProgram.run
      (code, rows) = true) :
    let problem := code.denoteWeighted language hwell
    let valid := (physicalRawRotationValidityProgram_eq_true_iff_valid
      language code hwell rows).mp haccepted
    let numbering := physicalRawVariableRotationNumbering
      language code hwell rows valid
    physicalBooleanCSPBaseNumericProgram.run (code, rows) =
      (numbering.rawCode problem).toNumeric := by
  let problem := code.denoteWeighted language hwell
  let valid := (physicalRawRotationValidityProgram_eq_true_iff_valid
    language code hwell rows).mp haccepted
  let numbering := physicalRawVariableRotationNumbering
    language code hwell rows valid
  let typed := valid.to_typed _ _ _ _
  have hmatch : PhysicalBooleanCSPBaseIncidence.Matches
      problem numbering (code, rows) := by
    refine {
      edgeCount := rawInstance_scopeEntryCount_eq_baseEdgeCount
        language code hwell numbering
      variableRows := ?_
      constraintRows := ?_ }
    · exact (typed.numbering_leftNumericRows problem
        (rawInstanceCanonicalVariableIndex language code hwell)
        (rawInstanceCanonicalOccurrenceIndex language code hwell)
        rows (rawInstanceCanonicalConstraintIndex language code hwell)).symm
    · have hright := rawInstanceRowMajorNumbering_constraintRows
        language code hwell numbering
      have heq :
          ((rawInstanceRowMajorNumbering language code hwell numbering).rawCode
            problem).right = (numbering.rawCode problem).right := rfl
      rw [heq] at hright
      exact hright
  rw [physicalBooleanCSPBaseNumericProgram_run]
  rcases hmatch with ⟨hedge, hleft, hright⟩
  simp only at hedge hleft hright
  have hleftNumeric :
      rows.map (fun row => (0, row)) =
        (numbering.rawCode problem).left.map Row.toNumeric := by
    rw [hleft]
    simp only [BooleanCSPIncidenceCodeOrder.rawCode,
      List.map_ofFn]
    congr 1
  have hrightNumeric :
      ((code.constraints.map (fun item => item.scope.length)).splitLengths
        (List.range code.scopeEntryCount)).map (fun row => (0, row)) =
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
            (fun row => (0, row)))) = _
  rw [hleftNumeric, hrightNumeric, hedge]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- For an accepted physical rotation table of a checked CSP, the
source-paid standard TM2 accepts exactly when its induced incidence
map is planar. No semantic embedding object or uncharged per-instance
map table is an input to this program. -/
theorem physicalRawMapPlanarityProgram_iff_planar
    {K : Type} [CommSemiring K]
    (language : WeightedLanguage K 2)
    (code : RawInstance)
    (hwell : code.WellFormed language.toIndexedArityFamily)
    (rows : List (List ℕ))
    (haccepted : physicalRawRotationValidityProgram.run
      (code, rows) = true) :
    physicalRawMapPlanarityProgram.run (code, rows) = true ↔
      (physicalRawAcceptedIncidenceMap
        language code hwell rows haccepted).IsPlanar := by
  let problem := code.denoteWeighted language hwell
  let valid := (physicalRawRotationValidityProgram_eq_true_iff_valid
    language code hwell rows).mp haccepted
  let numbering := physicalRawVariableRotationNumbering
    language code hwell rows valid
  let raw := numbering.rawCode problem
  let rotation := canonicalRotation raw
    (numbering.leftIncidence problem)
    (numbering.rightIncidence problem)
  let map := toMapCode raw rotation
  have hnumeric := physicalRawBaseNumeric_exact_accepted
    language code hwell rows haccepted
  change physicalBooleanCSPBaseNumericProgram.run (code, rows) =
    raw.toNumeric at hnumeric
  have hrotation := numericRawRotationTable_eq_toMapCode
    raw rotation (numbering.leftIncidence problem)
      (numbering.rightIncidence problem)
      (numbering.canonical_rotation_matches problem)
  have hpairing := numericRawPairingTable_eq_toMapCode
    raw rotation (numbering.leftIncidence problem)
  have hwellMap := toMapCode_wellFormed raw rotation
  change physicalRawMapPlanarityProgram.run (code, rows) = true ↔
    map.IsPlanar
  rw [physicalRawMapPlanarityProgram_run,
    Program.comp_run, hnumeric,
    numericRawMapTablesProgram_run,
    hrotation, hpairing]
  exact numericMapPlanarEulerProgram_mapCode map hwellMap

end SymPlGH.Bridge
