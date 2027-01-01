module

public import SymPlGH.Complexity.Structured.RationalMatrixVectorProgram
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion

/-!
# Source-paid selected-column scatter

A selected column list and a coefficient vector define a rectangular
matrix with one selected unit entry per coefficient. This standard
TM2 prints its action in the output positions paid by unit markers.
Repeated selected columns add their coefficients, as matrix
multiplication requires.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

abbrev RationalSelectedColumnScatterProgram.Q := ratBitEncoding
open RationalSelectedColumnScatterProgram
abbrev RationalSelectedColumnScatterProgram.QL := listBitEncoding Q
abbrev RationalSelectedColumnScatterProgram.N := natBitEncoding
abbrev RationalSelectedColumnScatterProgram.NL := listBitEncoding N
abbrev RationalSelectedColumnScatterProgram.Pair := prodBitEncoding N Q
private abbrev PairList := listBitEncoding Pair
abbrev RationalSelectedColumnScatterProgram.Source := prodBitEncoding NL QL
abbrev RationalSelectedColumnScatterProgram.EntryInput := prodBitEncoding N Pair
abbrev TargetInput := prodBitEncoding Source N
abbrev RationalSelectedColumnScatterProgram.U := listBitEncoding unitBitEncoding
abbrev RationalSelectedColumnScatterProgram.Input := prodBitEncoding Source U

/-- One selected coefficient contributes at its matching target
coordinate and zero elsewhere. -/
noncomputable def rationalSelectedColumnTermProgram :
    Program (ℕ × (ℕ × ℚ)) ℚ EntryInput Q := by
  let target := projectFirst N Pair
  let entry := projectSecond N Pair
  let column := (projectFirst N Q).comp entry
  let value := (projectSecond N Q).comp entry
  let matchFlag := equal.comp (target.fanout column)
  let zero := constant EntryInput Q 0
  exact (selectByBool Q).comp
    (matchFlag.fanout (value.fanout zero))

/-- The term is the value when the target is its column and zero otherwise. -/
@[simp] theorem rationalSelectedColumnTermProgram_run
    (target column : ℕ) (value : ℚ) :
    rationalSelectedColumnTermProgram.run
        (target, (column, value)) =
      if target = column then value else 0 := by
  simp [rationalSelectedColumnTermProgram]

private theorem rationalSelectedColumnTermProgram_run_fun
    (target : ℕ) :
    (fun entry : ℕ × ℚ =>
      rationalSelectedColumnTermProgram.run (target, entry)) =
    (fun entry => if target = entry.1 then entry.2 else 0) := by
  funext ⟨column, value⟩
  exact rationalSelectedColumnTermProgram_run target column value

/-- Sum all selected contributions at one requested target index. -/
noncomputable def rationalSelectedColumnEntryProgram :
    Program ((List ℕ × List ℚ) × ℕ) ℚ
      TargetInput Q := by
  let source := projectFirst Source N
  let target := projectSecond Source N
  let columns := (projectFirst NL QL).comp source
  let values := (projectSecond NL QL).comp source
  let paired := (zipFramedListsWithDefault N Q 0).comp
    (columns.fanout values)
  let terms := (retainedWordRow
    rationalSelectedColumnTermProgram).comp
      (target.fanout paired)
  exact rationalListSum.comp terms

/-- The entry at the target is the sum of the values whose selected column is the target, reading
    missing values as zero. -/
@[simp] theorem rationalSelectedColumnEntryProgram_run
    (columns : List ℕ) (values : List ℚ)
    (target : ℕ) :
    rationalSelectedColumnEntryProgram.run
        ((columns, values), target) =
      ((columns.mapIdx fun index column =>
        (column, values[index]?.getD 0)).map
          (fun entry => if target = entry.1 then entry.2 else 0)).sum := by
  simp [rationalSelectedColumnEntryProgram,
    rationalSelectedColumnTermProgram_run_fun]

/-- Print the full selected-column matrix action. The output marker
list determines the target dimension. -/
noncomputable def rationalSelectedColumnScatterProgram :
    Program ((List ℕ × List ℚ) × List Unit)
      (List ℚ) Input QL := by
  let source := projectFirst Source U
  let markers := projectSecond Source U
  let targets := unaryRange.comp
    ((framedListLengthUnary unitBitEncoding).comp markers)
  exact (retainedWordRow
    rationalSelectedColumnEntryProgram).comp
      (source.fanout targets)

/-- The program scatters the values into the selected columns of a vector with one entry per
    marker. -/
@[simp] theorem rationalSelectedColumnScatterProgram_run
    (columns : List ℕ) (values : List ℚ)
    (markers : List Unit) :
    rationalSelectedColumnScatterProgram.run
        ((columns, values), markers) =
      (List.range markers.length).map fun target =>
        rationalSelectedColumnEntryProgram.run
          ((columns, values), target) := by
  simp [rationalSelectedColumnScatterProgram]

end SymPlGH.Complexity.Structured
