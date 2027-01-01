module

public import SymPlGH.Problem.Potts.PottsCanvasRowLengths
public import PlanarHom.LocalListRecode
public import PlanarHom.LocalProgramBridge
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Costed regrouping of Potts canvas oracle answers

The numeric formula determines every row width. The source row-length
writer, source-to-local list recoder and checked framed splitter form one
standard-TM2 program that restores the nested answer table.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarHom.Complexity
open SymPlGH.Complexity.Structured

abbrev PottsCanvasRegroupProgram.formulaBits :=
  PlanarHom.ParsimoniousNorOneInThree.formulaEncoding.toFinEncoding
open PottsCanvasRegroupProgram

abbrev rationalBits :=
  PlanarHom.PottsCoefficientPrograms.fieldCode.toFinEncoding

abbrev rationalRows :=
  SymPlGH.listBitEncoding rationalBits

abbrev PottsCanvasRegroupProgram.numericRows :=
  SymPlGH.listBitEncoding SymPlGH.natBitEncoding

/-- Print the coefficient-row widths in the framed list format used by
the checked splitter. -/
noncomputable def canvasRowLengthsProgram :
    Program PlanarHom.ParsimoniousNorOneInThree.NumericFormula
      (List ℕ) formulaBits numericRows := by
  have hsource := fp_canvasRowLengths.comp
    (PlanarHom.LocalListRecode.fp_recode BitEncoding.nat)
  exact hsource.toLocalProgram numericRows (by intro _; rfl)

/-- Running `canvasRowLengthsProgram` on `f` returns `canvasRowLengths f`. -/
@[simp] theorem canvasRowLengthsProgram_run
    (f : PlanarHom.ParsimoniousNorOneInThree.NumericFormula) :
    canvasRowLengthsProgram.run f = canvasRowLengths f := rfl

/-- Split one flat list of rational oracle responses into the literal
source coefficient rows, using widths computed from the formula. -/
noncomputable def canvasRegroupAnswersProgram :
    Program
      (PlanarHom.ParsimoniousNorOneInThree.NumericFormula × List ℚ)
      (List (List ℚ))
      (SymPlGH.prodBitEncoding formulaBits rationalRows)
      (SymPlGH.listBitEncoding rationalRows) := by
  let source := projectFirst formulaBits rationalRows
  let answers := projectSecond formulaBits rationalRows
  let lengths := canvasRowLengthsProgram.comp source
  exact (splitByLengthsProgram rationalBits).comp
    (lengths.fanout answers)

/-- The regroup program splits the flat answers into rows of the canvas row lengths. -/
@[simp] theorem canvasRegroupAnswersProgram_run
    (f : PlanarHom.ParsimoniousNorOneInThree.NumericFormula)
    (answers : List ℚ) :
    canvasRegroupAnswersProgram.run (f, answers) =
      splitByLengths (canvasRowLengths f) answers := by
  simp [canvasRegroupAnswersProgram, splitByLengthsProgram_run]

end SymPlGH.GHStatement
