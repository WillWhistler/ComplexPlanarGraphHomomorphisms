module

public import SymPlGH.Problem.Potts.PottsCanvasCoefficientRecoveryProgram
public import PlanarHom.SourceListRecode
public import PlanarHom.LocalProgramBridge
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Costed outer recovery for the public Potts canvas

The physically recovered coefficient list is passed to the checked
three-colouring and positive-one-in-three recovery program. The input and
output are the exact fixed rational source encodings.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarHom.Complexity
open SymPlGH.Complexity.Structured

abbrev PottsCanvasRecoveryProgram.formulaCode :=
  PlanarHom.ParsimoniousNorOneInThree.formulaEncoding
open PottsCanvasRecoveryProgram
abbrev PottsCanvasRecoveryProgram.fieldCode :=
  PlanarHom.PottsCoefficientPrograms.fieldCode
abbrev PottsCanvasRecoveryProgram.formulaBits := formulaCode.toFinEncoding
abbrev PottsCanvasRecoveryProgram.fieldBits := fieldCode.toFinEncoding
abbrev PottsCanvasRecoveryProgram.fieldRows := SymPlGH.listBitEncoding fieldBits
abbrev PottsCanvasRecoveryProgram.inputBits :=
  SymPlGH.prodBitEncoding formulaBits fieldRows

/-- Convert the local coefficient-list packet to the source's rational
product codec and execute its outer recovery machine. -/
noncomputable def canvasOuterRecoveryProgram (q : ℕ) :
    Program
      (PlanarHom.ParsimoniousNorOneInThree.NumericFormula × List ℚ)
      ℕ inputBits SymPlGH.natBitEncoding := by
  have hfirst : FP (BitEncoding.ofLocal inputBits) formulaCode Prod.fst := by
    have h := FP.ofLocalProgram (projectFirst formulaBits fieldRows)
    exact h.transportOutput (by intro _; rfl)
  have hsecond : FP (BitEncoding.ofLocal inputBits)
      fieldCode.list Prod.snd := by
    have h := FP.ofLocalProgram (projectSecond formulaBits fieldRows)
    exact h.comp (PlanarHom.SourceListRecode.fp_recode fieldCode)
  have h := (hfirst.pair hsecond).comp
    (PlanarHom.PottsCanvasRecovery.fp_recover q)
  exact h.toLocalProgram SymPlGH.natBitEncoding
    (by intro _; rfl)

/-- Running `canvasOuterRecoveryProgram` on `(f, coefficients)` returns
    `PlanarHom.PottsCanvasRecovery.recover q (f, coefficients)`. -/
@[simp] theorem canvasOuterRecoveryProgram_run
    (q : ℕ)
    (f : PlanarHom.ParsimoniousNorOneInThree.NumericFormula)
    (coefficients : List ℚ) :
    (canvasOuterRecoveryProgram q).run (f, coefficients) =
      PlanarHom.PottsCanvasRecovery.recover q
        (f, coefficients) := rfl

/-- Complete polynomial-time recovery from a flat source-encoded rational
answer list. The program is total on arbitrary formula and answer words. -/
noncomputable def canvasFlatRecoveryProgram (q : ℕ) :
    Program
      (PlanarHom.ParsimoniousNorOneInThree.NumericFormula × List ℚ)
      ℕ inputBits SymPlGH.natBitEncoding := by
  let source := projectFirst formulaBits fieldRows
  exact (canvasOuterRecoveryProgram q).comp
    (source.fanout (canvasCoefficientsProgram q))

/-- On the actual public GH answers, the complete physical recovery
program returns the source positive-one-in-three count. -/
theorem canvasFlatRecoveryProgram_correct
    (q : ℕ) (hq : 3 ≤ q)
    (f : PlanarHom.ParsimoniousNorOneInThree.NumericFormula)
    (hf : PlanarHom.ParsimoniousNorOneInThree.NumericValid f) :
    (canvasFlatRecoveryProgram q).run
        (f, (publicCanvasQueries f hf).map
          (value (rationalPositivePottsPresentation q))) =
      PlanarHom.CountingPositiveOneInThree.count f := by
  simp only [canvasFlatRecoveryProgram, Program.comp_run,
    Program.fanout_run, canvasOuterRecoveryProgram_run]
  rw [show (projectFirst formulaBits fieldRows).run
      (f, (publicCanvasQueries f hf).map
        (value (rationalPositivePottsPresentation q))) = f from rfl]
  rw [canvasCoefficientsProgram_correct q f hf]
  exact pottsCanvas_public_recover_correct q hq f hf

end SymPlGH.GHStatement
