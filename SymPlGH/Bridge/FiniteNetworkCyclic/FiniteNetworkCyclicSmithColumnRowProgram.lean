module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithColumnRowSemantic
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithVariableRowAddition
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Source-paid sparse column addition on one cyclic row

The modulus is fixed in the standard TM2. The scalar and both column
indices are binary input fields. Each source term frame produces one
new target-column term, and a framed append retains the old terms.
The right-hand side is copied unchanged. The exact printed row has
the modular change-of-variables semantics proved separately.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev FiniteNetworkCyclicSmithColumnRowProgram.N := natBitEncoding
open FiniteNetworkCyclicSmithColumnRowProgram
abbrev FiniteNetworkCyclicSmithColumnRowProgram.Term := prodBitEncoding N N
abbrev FiniteNetworkCyclicSmithColumnRowProgram.Terms := listBitEncoding Term
abbrev FiniteNetworkCyclicSmithColumnRowProgram.Row := prodBitEncoding Terms N
abbrev FiniteNetworkCyclicSmithColumnRowProgram.Control := prodBitEncoding (prodBitEncoding N N) N
abbrev FiniteNetworkCyclicSmithColumnRowProgram.Cell := prodBitEncoding Control Term
abbrev FiniteNetworkCyclicSmithColumnRowProgram.Input := prodBitEncoding Control Row

/-- One source term prints the new target-column term. The coefficient
is zero unless the source term belongs to the selected source column. -/
noncomputable def cyclicColumnAddedTermProgram
    (modulus : ℕ) :
    Program (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) (ℕ × ℕ)
      Cell Term := by
  let control : Program _ ((ℕ × ℕ) × ℕ) Cell Control :=
    projectFirst Control Term
  let term : Program _ (ℕ × ℕ) Cell Term :=
    projectSecond Control Term
  let scalarSource : Program _ (ℕ × ℕ) Cell
      (prodBitEncoding N N) :=
    (projectFirst (prodBitEncoding N N) N).comp control
  let scalar : Program _ ℕ Cell N :=
    (projectFirst N N).comp scalarSource
  let source : Program _ ℕ Cell N :=
    (projectSecond N N).comp scalarSource
  let target : Program _ ℕ Cell N :=
    (projectSecond (prodBitEncoding N N) N).comp control
  let index : Program _ ℕ Cell N :=
    (projectFirst N N).comp term
  let coefficient : Program _ ℕ Cell N :=
    (projectSecond N N).comp term
  let chosen : Program _ Bool Cell boolBitEncoding :=
    equal.comp (index.fanout source)
  let scaled : Program _ ℕ Cell N :=
    (cyclicVariableProductResidueProgram modulus).comp
      (scalar.fanout coefficient)
  let outputCoefficient : Program _ ℕ Cell N :=
    (selectByBool N).comp
      (chosen.fanout
        (scaled.fanout (constant Cell N 0)))
  exact target.fanout outputCoefficient

/-- The added term program computes the term added to the target column. -/
@[simp] theorem cyclicColumnAddedTermProgram_run
    (modulus scalar source target : ℕ)
    (term : ℕ × ℕ) :
    (cyclicColumnAddedTermProgram modulus).run
        (((scalar, source), target), term) =
      (target, if term.1 = source then
        scalar * term.2 % modulus else 0) := by
  simp [cyclicColumnAddedTermProgram]

/-- Complete row writer with three source-paid binary controls and a
framed sparse source row. -/
noncomputable def cyclicColumnAddRowProgram
    (modulus : ℕ) :
    Program (((ℕ × ℕ) × ℕ) × NumericRow)
      NumericRow Input Row := by
  let control : Program _ ((ℕ × ℕ) × ℕ) Input Control :=
    projectFirst Control Row
  let row : Program _ NumericRow Input Row :=
    projectSecond Control Row
  let terms : Program _ (List (ℕ × ℕ)) Input Terms :=
    (projectFirst Terms N).comp row
  let rhs : Program _ ℕ Input N :=
    (projectSecond Terms N).comp row
  let added : Program _ (List (ℕ × ℕ)) Input Terms :=
    (retainedWordRow
      (cyclicColumnAddedTermProgram modulus)).comp
        (control.fanout terms)
  let allTerms : Program _ (List (ℕ × ℕ)) Input Terms :=
    (appendFramedList Term).comp
      (terms.fanout added)
  exact allTerms.fanout rhs

/-- The column addition program adds the scaled source column to the target column in a row. -/
@[simp] theorem cyclicColumnAddRowProgram_run
    (modulus scalar source target : ℕ)
    (row : NumericRow) :
    (cyclicColumnAddRowProgram modulus).run
        (((scalar, source), target), row) =
      (addColumnTerms modulus scalar source target row.1,
        row.2) := by
  simp [cyclicColumnAddRowProgram, addColumnTerms]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
