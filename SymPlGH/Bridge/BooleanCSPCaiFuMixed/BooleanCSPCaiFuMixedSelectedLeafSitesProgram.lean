module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedSelectedLeafSites
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76OneUnaryLeafSitesProgram

/-!
# Costed exceptional leaf-site extraction

The standard-TM2 printer pairs each numeric constraint with its
physical right row, keeps that row's old edge IDs exactly when its
label is the single exceptional symbol, and flattens the selected
blocks in original right-row order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2NatShift

abbrev N_booleanCSPCaiFuMixedSelectedLeafSitesProgram := natBitEncoding
abbrev L_booleanCSPCaiFuMixedSelectedLeafSitesProgram := listBitEncoding N_booleanCSPCaiFuMixedSelectedLeafSitesProgram
abbrev C_booleanCSPCaiFuMixedSelectedLeafSitesProgram := RawConstraint.bitEncoding
abbrev Pair_booleanCSPCaiFuMixedSelectedLeafSitesProgram := prodBitEncoding C_booleanCSPCaiFuMixedSelectedLeafSitesProgram L_booleanCSPCaiFuMixedSelectedLeafSitesProgram
abbrev Source_booleanCSPCaiFuMixedSelectedLeafSitesProgram :=
  prodBitEncoding RawInstance.complexityBitEncoding rawCodeBitEncoding

/-- A fixed label test selects the complete ordered physical right
port row, or the empty row. -/
noncomputable def caiFuMixedSelectedLeafPairProgram
    (exceptionalLabel : ℕ) :
    Program (RawConstraint × List ℕ) (List ℕ) Pair_booleanCSPCaiFuMixedSelectedLeafSitesProgram L_booleanCSPCaiFuMixedSelectedLeafSitesProgram := by
  let numeric : Program _ RawConstraint Pair_booleanCSPCaiFuMixedSelectedLeafSitesProgram C_booleanCSPCaiFuMixedSelectedLeafSitesProgram :=
    projectFirst C_booleanCSPCaiFuMixedSelectedLeafSitesProgram L_booleanCSPCaiFuMixedSelectedLeafSitesProgram
  let ports : Program _ (List ℕ) Pair_booleanCSPCaiFuMixedSelectedLeafSitesProgram L_booleanCSPCaiFuMixedSelectedLeafSitesProgram :=
    projectSecond C_booleanCSPCaiFuMixedSelectedLeafSitesProgram L_booleanCSPCaiFuMixedSelectedLeafSitesProgram
  let label := RawConstraint.labelProgram.comp numeric
  let target := constant Pair_booleanCSPCaiFuMixedSelectedLeafSitesProgram N_booleanCSPCaiFuMixedSelectedLeafSitesProgram exceptionalLabel
  let selected := equal.comp (label.fanout target)
  let empty := constant Pair_booleanCSPCaiFuMixedSelectedLeafSitesProgram L_booleanCSPCaiFuMixedSelectedLeafSitesProgram []
  exact (selectByBool L_booleanCSPCaiFuMixedSelectedLeafSitesProgram).comp
    (selected.fanout (ports.fanout empty))

/-- The leaf pair program returns the ports of an exceptional row and nothing otherwise. -/
@[simp] theorem caiFuMixedSelectedLeafPairProgram_run
    (exceptionalLabel : ℕ)
    (row : RawConstraint) (ports : List ℕ) :
    (caiFuMixedSelectedLeafPairProgram exceptionalLabel).run
      (row, ports) =
        if row.label = exceptionalLabel then ports else [] := by
  simp [caiFuMixedSelectedLeafPairProgram]

/-- Read both source rows and print all selected old edge IDs through
standard-TM2 framed-list combinators. The machine is total on
malformed pairs, using empty right rows when one side is shorter. -/
noncomputable def caiFuMixedSelectedLeafSitesProgram
    (exceptionalLabel : ℕ) :
    Program (RawInstance × RawCode) (List ℕ) Source_booleanCSPCaiFuMixedSelectedLeafSitesProgram L_booleanCSPCaiFuMixedSelectedLeafSitesProgram := by
  let numeric : Program _ RawInstance Source_booleanCSPCaiFuMixedSelectedLeafSitesProgram
      RawInstance.complexityBitEncoding :=
    projectFirst RawInstance.complexityBitEncoding rawCodeBitEncoding
  let base : Program _ RawCode Source_booleanCSPCaiFuMixedSelectedLeafSitesProgram rawCodeBitEncoding :=
    projectSecond RawInstance.complexityBitEncoding rawCodeBitEncoding
  let rows := RawInstance.constraintsFrameProgram.comp numeric
  let right := caiFuCor76PowerRightRowsProgram.comp base
  let pairs := (zipFramedListsWithDefault C_booleanCSPCaiFuMixedSelectedLeafSitesProgram L_booleanCSPCaiFuMixedSelectedLeafSitesProgram []).comp
    (rows.fanout right)
  exact (flattenFramedList N_booleanCSPCaiFuMixedSelectedLeafSitesProgram).comp
    ((mapFramedList
      (caiFuMixedSelectedLeafPairProgram exceptionalLabel)).comp pairs)

/-- On a certified encoded mixed source, the paid printer returns
literally the exceptional physical old edge IDs, with no entries
for ordinary rows. -/
theorem caiFuMixedSelectedLeafSitesProgram_sourceExact
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table)) :
    (caiFuMixedSelectedLeafSitesProgram P.palette.right.length).run
      input.val =
      (caiFuMixedSelectedLeafSites input.val.1 input.val.2
        P.palette.right.length).map Fin.val := by
  let code := input.val.1
  let base := input.val.2
  have hlength : code.constraints.length = base.right.length :=
    (input.rowCounts P (caiFuCor76MixedLanguage P table)).2.symm
  change (((zipFramedListsWithDefault C_booleanCSPCaiFuMixedSelectedLeafSitesProgram L_booleanCSPCaiFuMixedSelectedLeafSitesProgram []).run
      (code.constraints,
        caiFuCor76PowerRightRowsProgram.run base)).map
          (caiFuMixedSelectedLeafPairProgram
            P.palette.right.length).run).flatten = _
  rw [caiFuCor76PowerRightRowsProgram_run]
  rw [zipFramedListsWithDefault_eq_zip_of_length_eq
    C_booleanCSPCaiFuMixedSelectedLeafSitesProgram L_booleanCSPCaiFuMixedSelectedLeafSitesProgram [] code.constraints
    (base.right.map fun row => row.ports.map Fin.val)
    (by simpa using hlength)]
  rw [List.zip_map_right]
  simp only [List.map_map, List.map_flatMap,
    caiFuMixedSelectedLeafSites, Function.comp_def]
  rw [List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro pair _
  rcases pair with ⟨row, right⟩
  by_cases h : row.label = P.palette.right.length
  · simp [h]
  · simp [h]

abbrev BooleanCSPCaiFuMixedSelectedLeafSitesProgram.Control := prodBitEncoding boolBitEncoding N_booleanCSPCaiFuMixedSelectedLeafSitesProgram
open BooleanCSPCaiFuMixedSelectedLeafSitesProgram
abbrev BooleanCSPCaiFuMixedSelectedLeafSitesProgram.Tables := prodBitEncoding L_booleanCSPCaiFuMixedSelectedLeafSitesProgram L_booleanCSPCaiFuMixedSelectedLeafSitesProgram

/-- The framed source-site word becomes the literal old-dart marker
controls, one per selected occurrence edge. -/
noncomputable def caiFuMixedSelectedLeafControlsProgram
    (exceptionalLabel : ℕ) :
    Program (RawInstance × RawCode) (List (Bool × ℕ))
      Source_booleanCSPCaiFuMixedSelectedLeafSitesProgram (listBitEncoding Control) :=
  (mapFramedList
    ((constant N_booleanCSPCaiFuMixedSelectedLeafSitesProgram boolBitEncoding true).fanout doubleProgram)).comp
      (caiFuMixedSelectedLeafSitesProgram exceptionalLabel)

/-- One standard-TM2 program prints the complete numerical rotation
and pairing tables after inserting leaves only at exceptional sites.
The public input is the numeric CSP together with its physical raw
incidence code. -/
noncomputable def caiFuMixedSelectedLeafMapTablesProgram
    (exceptionalLabel : ℕ) :
    Program (RawInstance × RawCode) (List ℕ × List ℕ)
      Source_booleanCSPCaiFuMixedSelectedLeafSitesProgram Tables := by
  let base : Program _ RawCode Source_booleanCSPCaiFuMixedSelectedLeafSitesProgram rawCodeBitEncoding :=
    projectSecond RawInstance.complexityBitEncoding rawCodeBitEncoding
  let tables := numericRawMapTablesProgram.comp
    (Gaussian.rawCodeToNumericProgram.comp base)
  let controls := caiFuMixedSelectedLeafControlsProgram exceptionalLabel
  exact markerLeafNumericSourceProgram.comp (tables.fanout controls)

/-- The leaf map tables program computes the leaf tables from the rotation and pairing tables of
    the base code. -/
@[simp] theorem caiFuMixedSelectedLeafMapTablesProgram_run
    (exceptionalLabel : ℕ) (code : RawInstance) (base : RawCode) :
    (caiFuMixedSelectedLeafMapTablesProgram exceptionalLabel).run
      (code, base) =
    markerLeafNumericSourceProgram.run
      ((numericRawRotationTable base.toNumeric,
          numericRawPairingTable base.toNumeric),
        (caiFuMixedSelectedLeafControlsProgram
          exceptionalLabel).run (code, base)) := by
  simp [caiFuMixedSelectedLeafMapTablesProgram,
    numericRawMapTablesProgram_run]

end SymPlGH.Bridge
