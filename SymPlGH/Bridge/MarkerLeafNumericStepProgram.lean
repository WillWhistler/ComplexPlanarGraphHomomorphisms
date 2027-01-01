module

public import SymPlGH.Bridge.MarkerLeafIsolatedTablesProgram
public import SymPlGH.Complexity.Structured.Conditional

/-!
# One source-paid marker table step

A Boolean control bit distinguishes attachment at an old dart from adding
one isolated marker edge. Both branches use physical numeric table writers.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Source
open SymPlGH.Problem.Potts
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_markerLeafNumericStepProgram := natBitEncoding
abbrev NL_markerLeafNumericStepProgram := listBitEncoding N_markerLeafNumericStepProgram
abbrev Rows_markerLeafNumericStepProgram := prodBitEncoding NL_markerLeafNumericStepProgram NL_markerLeafNumericStepProgram
abbrev MarkerLeafNumericStepProgram.Control := prodBitEncoding boolBitEncoding N_markerLeafNumericStepProgram
open MarkerLeafNumericStepProgram
abbrev Input_markerLeafNumericStepProgram := prodBitEncoding Control Rows_markerLeafNumericStepProgram

noncomputable def controlField :
    Program ((Bool × ℕ) × (List ℕ × List ℕ)) (Bool × ℕ)
      Input_markerLeafNumericStepProgram Control :=
  projectFirst Control Rows_markerLeafNumericStepProgram

noncomputable def attachedField :
    Program ((Bool × ℕ) × (List ℕ × List ℕ)) Bool
      Input_markerLeafNumericStepProgram boolBitEncoding :=
  (projectFirst boolBitEncoding N_markerLeafNumericStepProgram).comp controlField

noncomputable def siteField_markerLeafNumericStepProgram :
    Program ((Bool × ℕ) × (List ℕ × List ℕ)) ℕ Input_markerLeafNumericStepProgram N_markerLeafNumericStepProgram :=
  (projectSecond boolBitEncoding N_markerLeafNumericStepProgram).comp controlField

noncomputable def tablesField_markerLeafNumericStepProgram :
    Program ((Bool × ℕ) × (List ℕ × List ℕ))
      (List ℕ × List ℕ) Input_markerLeafNumericStepProgram Rows_markerLeafNumericStepProgram :=
  projectSecond Control Rows_markerLeafNumericStepProgram

/-- Execute one attached or isolated marker update on complete numeric
rotation and pairing tables. -/
noncomputable def markerLeafNumericStepProgram :
    Program ((Bool × ℕ) × (List ℕ × List ℕ))
      (List ℕ × List ℕ) Input_markerLeafNumericStepProgram Rows_markerLeafNumericStepProgram :=
  (selectByBool Rows_markerLeafNumericStepProgram).comp
    (attachedField.fanout
      ((pendantTables.comp (siteField_markerLeafNumericStepProgram.fanout tablesField_markerLeafNumericStepProgram)).fanout
        (isolatedMarkerTablesProgram.comp tablesField_markerLeafNumericStepProgram)))

/-- The marker leaf step program computes one marker leaf step. -/
@[simp] theorem markerLeafNumericStepProgram_run
    (attached : Bool) (site : ℕ) (tables : List ℕ × List ℕ) :
    markerLeafNumericStepProgram.run ((attached, site), tables) =
      if attached then pendantNumericTables site tables else
        (tables.1 ++ [tables.1.length, tables.1.length + 1],
         tables.2 ++ [tables.1.length + 1, tables.1.length]) := by
  cases attached <;> simp [markerLeafNumericStepProgram,
    attachedField, siteField_markerLeafNumericStepProgram, tablesField_markerLeafNumericStepProgram, controlField,
    selectByBool_run]

/-- The attachment branch prints exactly the numbered surgically
attached map when its site is a genuine old dart. -/
theorem markerLeafNumericStepProgram_attached
    (code : MapCode) (hwell : code.WellFormed)
    (site : Fin code.dartCount) :
    markerLeafNumericStepProgram.run
        ((true, site.val), markerMapNumericTables code) =
      markerMapNumericTables (code.attachMarkerLeaf site) := by
  rw [markerLeafNumericStepProgram_run, ite_eq_left rfl]
  exact (attached_marker_numeric_tables code hwell site).symm

/-- The isolated branch prints exactly the numbered disjoint marker
component; its site field is ignored. -/
theorem markerLeafNumericStepProgram_isolated
    (code : MapCode) (site : ℕ) :
    markerLeafNumericStepProgram.run
        ((false, site), markerMapNumericTables code) =
      markerMapNumericTables (code.disjointSum MapCode.markerEdgeMap) := by
  rw [markerLeafNumericStepProgram_run, ite_eq_right Bool.false_ne_true]
  simpa [markerMapNumericTables] using
    (isolated_marker_numeric_tables code).symm

end SymPlGH.Bridge
