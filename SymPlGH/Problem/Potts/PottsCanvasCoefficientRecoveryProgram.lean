module

public import SymPlGH.Problem.Potts.PottsCanvasInnerRecoveryProgram
public import PlanarHom.LocalListRecode
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.FramedListMap

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
# Costed recovery of all Potts canvas coefficients

The source coefficient-query list and the regrouped answer rows are
paired by physical list position. A missing answer row is replaced by
the empty row, making the program total on arbitrary input words.
-/

noncomputable section

namespace SymPlGH.GHStatement

open PlanarHom.Complexity
open PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Complexity.Structured

abbrev PottsCanvasCoefficientRecoveryProgram.formulaCode :=
  PlanarHom.ParsimoniousNorOneInThree.formulaEncoding
open PottsCanvasCoefficientRecoveryProgram
abbrev PottsCanvasCoefficientRecoveryProgram.coefficientCode :=
  PlanarHom.PottsCoefficientPrograms.inputEncoding
abbrev PottsCanvasCoefficientRecoveryProgram.fieldCode :=
  PlanarHom.PottsCoefficientPrograms.fieldCode
abbrev PottsCanvasCoefficientRecoveryProgram.formulaBits := formulaCode.toFinEncoding
abbrev PottsCanvasCoefficientRecoveryProgram.coefficientBits := coefficientCode.toFinEncoding
abbrev PottsCanvasCoefficientRecoveryProgram.fieldBits := fieldCode.toFinEncoding
abbrev PottsCanvasCoefficientRecoveryProgram.fieldRows := SymPlGH.listBitEncoding fieldBits
abbrev coefficientRows :=
  SymPlGH.listBitEncoding coefficientBits

/-- Print the outer coefficient-query list in local framed form. -/
noncomputable def canvasCoefficientQueriesProgram :
    Program PlanarHom.ParsimoniousNorOneInThree.NumericFormula
      (List (ℕ × PlanarHom.Complexity.MixedCode))
      formulaBits coefficientRows := by
  have hsource : FP formulaCode coefficientCode.list
      (fun f => PlanarHom.PottsSourceCoefficientQueries.queries
        (PlanarHom.PottsCanvasSourceReduction.data f)) := by
    have h := PlanarHom.PottsCanvasSourceReduction.fp_prepare
    exact h.comp (fp_snd _ _)
  have hlocal := hsource.comp
    (PlanarHom.LocalListRecode.fp_recode coefficientCode)
  exact hlocal.toLocalProgram coefficientRows (by intro _; rfl)

/-- Running `canvasCoefficientQueriesProgram` on `f` returns
    `PlanarHom.PottsSourceCoefficientQueries.queries (PlanarHom.PottsCanvasSourceReduction.data
    f)`. -/
@[simp] theorem canvasCoefficientQueriesProgram_run
    (f : PlanarHom.ParsimoniousNorOneInThree.NumericFormula) :
    canvasCoefficientQueriesProgram.run f =
      PlanarHom.PottsSourceCoefficientQueries.queries
        (PlanarHom.PottsCanvasSourceReduction.data f) := rfl

/-- Complete polynomial-time coefficient-list recovery from the source
formula and a flat rational answer list. -/
noncomputable def canvasCoefficientsProgram (q : ℕ) :
    Program
      (PlanarHom.ParsimoniousNorOneInThree.NumericFormula × List ℚ)
      (List ℚ)
      (SymPlGH.prodBitEncoding formulaBits fieldRows)
      fieldRows := by
  let input := SymPlGH.prodBitEncoding formulaBits fieldRows
  let source := projectFirst formulaBits fieldRows
  let coefficients := canvasCoefficientQueriesProgram.comp source
  let rows := canvasRegroupAnswersProgram
  let joined := (zipFramedListsWithDefault
    coefficientBits fieldRows ([] : List ℚ)).comp
      (coefficients.fanout rows)
  exact (mapFramedList (canvasInnerRecoveryProgram q)).comp joined

/-- On a complete answer table the physical default is never used. -/
theorem canvasCoefficientsProgram_run_of_complete
    (q : ℕ)
    (f : PlanarHom.ParsimoniousNorOneInThree.NumericFormula)
    (answers : List ℚ)
    (hcomplete :
      (PlanarHom.PottsSourceCoefficientQueries.queries
        (PlanarHom.PottsCanvasSourceReduction.data f)).length =
        (splitByLengths (canvasRowLengths f) answers).length) :
    (canvasCoefficientsProgram q).run (f, answers) =
      canvasCoefficientsFromFlat q f answers := by
  simp only [canvasCoefficientsProgram, Program.comp_run,
    Program.fanout_run, canvasCoefficientQueriesProgram_run,
    canvasRegroupAnswersProgram_run, mapFramedList_run]
  rw [show (projectFirst formulaBits fieldRows).run (f, answers) = f from rfl]
  rw [zipFramedListsWithDefault_eq_zip_of_length_eq
    coefficientBits fieldRows [] _ _ hcomplete]
  rfl

/-- On the actual public GH oracle answers, the physical coefficient
program returns the exact coefficient list consumed by the outer source
recovery. -/
theorem canvasCoefficientsProgram_correct
    (q : ℕ)
    (f : PlanarHom.ParsimoniousNorOneInThree.NumericFormula)
    (hf : PlanarHom.ParsimoniousNorOneInThree.NumericValid f) :
    (canvasCoefficientsProgram q).run
        (f, (publicCanvasQueries f hf).map
          (value (rationalPositivePottsPresentation q))) =
      pottsCanvasPublicAnswers q f hf := by
  rw [canvasCoefficientsProgram_run_of_complete]
  · exact canvasCoefficientsFromFlat_correct q f hf
  · rw [canvasRowLengths]
    rw [publicCanvasAnswers_split q f hf]
    simp [publicCanvasRows]

end SymPlGH.GHStatement
