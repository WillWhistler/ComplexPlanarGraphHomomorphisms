module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPhysicalBaseIncidencePrinter
public import SymPlGH.Complexity.Structured.IndexedRetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.Natural

/-!
# Source-paid numeric rows for the temporary Boolean copy target

The complete base incidence code supplies every occurrence edge and its
ordered rows. A physically encoded right-label list and marker label
choose the fixed-palette constraints. The temporary copy labels use a
fixed left-palette offset followed by the physical variable-row index.
Each variable receives one new marker edge in its final local port.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_booleanCSPPhysicalTemporaryNumericPrinter := natBitEncoding
abbrev BooleanCSPPhysicalTemporaryNumericPrinter.NL := listBitEncoding N_booleanCSPPhysicalTemporaryNumericPrinter
open BooleanCSPPhysicalTemporaryNumericPrinter
abbrev Row_booleanCSPPhysicalTemporaryNumericPrinter := numericRowBitEncoding
abbrev BooleanCSPPhysicalTemporaryNumericPrinter.Rows := listBitEncoding Row_booleanCSPPhysicalTemporaryNumericPrinter
abbrev BooleanCSPPhysicalTemporaryNumericPrinter.Labels := prodBitEncoding NL N_booleanCSPPhysicalTemporaryNumericPrinter
abbrev BooleanCSPPhysicalTemporaryNumericPrinter.Input := prodBitEncoding numericCodeBitEncoding Labels
abbrev BooleanCSPPhysicalTemporaryNumericPrinter.Indexed := prodBitEncoding N_booleanCSPPhysicalTemporaryNumericPrinter (prodBitEncoding N_booleanCSPPhysicalTemporaryNumericPrinter Row_booleanCSPPhysicalTemporaryNumericPrinter)

/-- All palette label choices not determined by the base geometry are
physically present. -/
abbrev PhysicalTemporaryRightLabels := List ℕ × ℕ

/-- Append one marker edge and assign its temporary copy label. -/
noncomputable def numericTemporaryLeftCellProgram (copyOffset : ℕ) :
    Program (ℕ × (ℕ × NumericRow)) NumericRow Indexed Row_booleanCSPPhysicalTemporaryNumericPrinter := by
  let retained : Program _ ℕ Indexed N_booleanCSPPhysicalTemporaryNumericPrinter := projectFirst N_booleanCSPPhysicalTemporaryNumericPrinter (prodBitEncoding N_booleanCSPPhysicalTemporaryNumericPrinter Row_booleanCSPPhysicalTemporaryNumericPrinter)
  let indexed : Program _ (ℕ × NumericRow) Indexed (prodBitEncoding N_booleanCSPPhysicalTemporaryNumericPrinter Row_booleanCSPPhysicalTemporaryNumericPrinter) :=
    projectSecond N_booleanCSPPhysicalTemporaryNumericPrinter (prodBitEncoding N_booleanCSPPhysicalTemporaryNumericPrinter Row_booleanCSPPhysicalTemporaryNumericPrinter)
  let index : Program _ ℕ Indexed N_booleanCSPPhysicalTemporaryNumericPrinter :=
    (projectFirst N_booleanCSPPhysicalTemporaryNumericPrinter Row_booleanCSPPhysicalTemporaryNumericPrinter).comp indexed
  let row : Program _ NumericRow Indexed Row_booleanCSPPhysicalTemporaryNumericPrinter :=
    (projectSecond N_booleanCSPPhysicalTemporaryNumericPrinter Row_booleanCSPPhysicalTemporaryNumericPrinter).comp indexed
  let ports : Program _ (List ℕ) Indexed NL :=
    (projectSecond N_booleanCSPPhysicalTemporaryNumericPrinter NL).comp row
  let label := add.comp ((constant Indexed N_booleanCSPPhysicalTemporaryNumericPrinter copyOffset).fanout index)
  let marker := add.comp (retained.fanout index)
  let extendedPorts := (appendFramedList N_booleanCSPPhysicalTemporaryNumericPrinter).comp
    (ports.fanout ((singletonFramedList N_booleanCSPPhysicalTemporaryNumericPrinter).comp marker))
  exact label.fanout extendedPorts

/-- The temporary left cell program gives row `index` the label `copyOffset + index` and appends
    the port `edgeCount + index`. -/
@[simp] theorem numericTemporaryLeftCellProgram_run
    (copyOffset edgeCount index : ℕ) (row : NumericRow) :
    (numericTemporaryLeftCellProgram copyOffset).run
        (edgeCount, (index, row)) =
      (copyOffset + index, row.2 ++ [edgeCount + index]) := rfl

/-- One marker leaf uses the physical marker label and its own new edge. -/
noncomputable def numericTemporaryMarkerCellProgram :
    Program ((ℕ × ℕ) × (ℕ × NumericRow)) NumericRow
      (prodBitEncoding (prodBitEncoding N_booleanCSPPhysicalTemporaryNumericPrinter N_booleanCSPPhysicalTemporaryNumericPrinter) (prodBitEncoding N_booleanCSPPhysicalTemporaryNumericPrinter Row_booleanCSPPhysicalTemporaryNumericPrinter))
      Row_booleanCSPPhysicalTemporaryNumericPrinter := by
  let retained : Program _ (ℕ × ℕ) _ (prodBitEncoding N_booleanCSPPhysicalTemporaryNumericPrinter N_booleanCSPPhysicalTemporaryNumericPrinter) :=
    projectFirst (prodBitEncoding N_booleanCSPPhysicalTemporaryNumericPrinter N_booleanCSPPhysicalTemporaryNumericPrinter) (prodBitEncoding N_booleanCSPPhysicalTemporaryNumericPrinter Row_booleanCSPPhysicalTemporaryNumericPrinter)
  let indexRow : Program _ (ℕ × NumericRow) _ (prodBitEncoding N_booleanCSPPhysicalTemporaryNumericPrinter Row_booleanCSPPhysicalTemporaryNumericPrinter) :=
    projectSecond (prodBitEncoding N_booleanCSPPhysicalTemporaryNumericPrinter N_booleanCSPPhysicalTemporaryNumericPrinter) (prodBitEncoding N_booleanCSPPhysicalTemporaryNumericPrinter Row_booleanCSPPhysicalTemporaryNumericPrinter)
  let edge : Program _ ℕ _ N_booleanCSPPhysicalTemporaryNumericPrinter := (projectFirst N_booleanCSPPhysicalTemporaryNumericPrinter N_booleanCSPPhysicalTemporaryNumericPrinter).comp retained
  let label : Program _ ℕ _ N_booleanCSPPhysicalTemporaryNumericPrinter := (projectSecond N_booleanCSPPhysicalTemporaryNumericPrinter N_booleanCSPPhysicalTemporaryNumericPrinter).comp retained
  let index : Program _ ℕ _ N_booleanCSPPhysicalTemporaryNumericPrinter := (projectFirst N_booleanCSPPhysicalTemporaryNumericPrinter Row_booleanCSPPhysicalTemporaryNumericPrinter).comp indexRow
  let marker := add.comp (edge.fanout index)
  exact label.fanout ((singletonFramedList N_booleanCSPPhysicalTemporaryNumericPrinter).comp marker)

/-- The marker cell program writes the marker row of a variable. -/
@[simp] theorem numericTemporaryMarkerCellProgram_run
    (edgeCount markerLabel index : ℕ) (row : NumericRow) :
    numericTemporaryMarkerCellProgram.run
        ((edgeCount, markerLabel), (index, row)) =
      (markerLabel, [edgeCount + index]) := rfl

/-- Replace a dummy constraint-row label by its explicitly supplied
right-palette label while keeping the ordered occurrence ports. -/
noncomputable def numericTemporaryConstraintCellProgram :
    Program (NumericRow × ℕ) NumericRow
      (prodBitEncoding Row_booleanCSPPhysicalTemporaryNumericPrinter N_booleanCSPPhysicalTemporaryNumericPrinter) Row_booleanCSPPhysicalTemporaryNumericPrinter := by
  let row : Program _ NumericRow _ Row_booleanCSPPhysicalTemporaryNumericPrinter := projectFirst Row_booleanCSPPhysicalTemporaryNumericPrinter N_booleanCSPPhysicalTemporaryNumericPrinter
  let label : Program _ ℕ _ N_booleanCSPPhysicalTemporaryNumericPrinter := projectSecond Row_booleanCSPPhysicalTemporaryNumericPrinter N_booleanCSPPhysicalTemporaryNumericPrinter
  let ports := (projectSecond N_booleanCSPPhysicalTemporaryNumericPrinter NL).comp row
  exact label.fanout ports

/-- The constraint cell program relabels a constraint row. -/
@[simp] theorem numericTemporaryConstraintCellProgram_run
    (row : NumericRow) (label : ℕ) :
    numericTemporaryConstraintCellProgram.run (row, label) =
      (label, row.2) := rfl

/-- The complete proof-free temporary target. Malformed label-list
lengths use zero for missing constraint labels; exactness below uses
physically complete lists. -/
noncomputable def numericTemporaryTargetProgram (copyOffset : ℕ) :
    Program (NumericCode × PhysicalTemporaryRightLabels) NumericCode
      Input numericCodeBitEncoding := by
  let code : Program _ NumericCode Input numericCodeBitEncoding :=
    projectFirst numericCodeBitEncoding Labels
  let labels : Program _ PhysicalTemporaryRightLabels Input Labels :=
    projectSecond numericCodeBitEncoding Labels
  let edge : Program _ ℕ Input N_booleanCSPPhysicalTemporaryNumericPrinter := numericCountProgram.comp code
  let left : Program _ (List NumericRow) Input Rows :=
    (numericSideProgram false).comp code
  let right : Program _ (List NumericRow) Input Rows :=
    (numericSideProgram true).comp code
  let constraintLabels : Program _ (List ℕ) Input NL :=
    (projectFirst NL N_booleanCSPPhysicalTemporaryNumericPrinter).comp labels
  let markerLabel : Program _ ℕ Input N_booleanCSPPhysicalTemporaryNumericPrinter :=
    (projectSecond NL N_booleanCSPPhysicalTemporaryNumericPrinter).comp labels
  let count := add.comp
    (edge.fanout ((lengthFramedList Row_booleanCSPPhysicalTemporaryNumericPrinter).comp left))
  let leftTarget :=
    (indexedRetainedWordRow
      (numericTemporaryLeftCellProgram copyOffset)).comp
        (edge.fanout left)
  let rightConstraints :=
    (mapFramedList numericTemporaryConstraintCellProgram).comp
      ((zipFramedListsWithDefault Row_booleanCSPPhysicalTemporaryNumericPrinter N_booleanCSPPhysicalTemporaryNumericPrinter 0).comp
        (right.fanout constraintLabels))
  let rightMarkers :=
    (indexedRetainedWordRow numericTemporaryMarkerCellProgram).comp
      ((edge.fanout markerLabel).fanout left)
  let rightTarget := (appendFramedList Row_booleanCSPPhysicalTemporaryNumericPrinter).comp
    (rightConstraints.fanout rightMarkers)
  exact count.fanout (leftTarget.fanout rightTarget)

/-- The temporary target program computes the temporary numeric target. -/
@[simp] theorem numericTemporaryTargetProgram_run
    (copyOffset : ℕ) (base : NumericCode)
    (labels : PhysicalTemporaryRightLabels) :
    (numericTemporaryTargetProgram copyOffset).run (base, labels) =
      (base.1 + base.2.1.length,
        (base.2.1.mapIdx (fun index row =>
            (copyOffset + index, row.2 ++ [base.1 + index])),
          (base.2.2.mapIdx (fun index row =>
            (labels.1[index]?.getD 0, row.2)) ++
            base.2.1.mapIdx (fun index _ =>
              (labels.2, [base.1 + index]))))) := by
  simp [numericTemporaryTargetProgram, numericCountProgram,
    numericSideProgram,
    numericTemporaryLeftCellProgram_run,
    numericTemporaryMarkerCellProgram_run]
  simp [List.mapIdx_eq_ofFn, numericTemporaryConstraintCellProgram]
  funext index
  rfl

end SymPlGH.Bridge
