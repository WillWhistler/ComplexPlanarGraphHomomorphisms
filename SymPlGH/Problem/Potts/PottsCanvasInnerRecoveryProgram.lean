module

public import SymPlGH.Problem.Potts.PottsCanvasRegroupProgram
public import PlanarHom.SourceListRecode
public import PlanarHom.LocalProgramBridge
public import SymPlGH.Complexity.Structured.ProductRouting

/-!
# Costed recovery of one Potts coefficient row

The checked source coefficient program consumes source list frames. The
public regrouping program supplies local list tokens. A physical recoder
restores the source list word before the checked coefficient program runs.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarHom.Complexity
open PlanarHom.Complexity.PairProjectionMachines
open SymPlGH.Complexity.Structured

abbrev PottsCanvasInnerRecoveryProgram.coefficientCode :=
  PlanarHom.PottsCoefficientPrograms.inputEncoding
open PottsCanvasInnerRecoveryProgram

abbrev PottsCanvasInnerRecoveryProgram.fieldCode :=
  PlanarHom.PottsCoefficientPrograms.fieldCode

abbrev PottsCanvasInnerRecoveryProgram.coefficientBits := coefficientCode.toFinEncoding
abbrev PottsCanvasInnerRecoveryProgram.fieldBits := fieldCode.toFinEncoding
abbrev PottsCanvasInnerRecoveryProgram.fieldRows := SymPlGH.listBitEncoding fieldBits

theorem fp_innerCoefficientRecover (q : ℕ) :
    FP (coefficientCode.prod fieldCode.list) fieldCode
      (fun p : (ℕ × PlanarHom.Complexity.MixedCode) × List ℚ =>
        PlanarHom.PottsCoefficientPrograms.recover q
          ((PlanarHom.PottsCoefficientPrograms.prepare p.1).1, p.2)) := by
  have hmeta := PlanarHom.PottsCoefficientPrograms.fp_prepare.comp
    (fp_fst _ _)
  have hfirst := (fp_fst coefficientCode fieldCode.list).comp hmeta
  have hsecond := fp_snd coefficientCode fieldCode.list
  exact (hfirst.pair hsecond).comp
    (PlanarHom.PottsCoefficientPrograms.fp_recover q)

/-- One grouped public answer row is recoded and passed to the source's
exact rational coefficient recovery program. -/
noncomputable def canvasInnerRecoveryProgram (q : ℕ) :
    Program ((ℕ × PlanarHom.Complexity.MixedCode) × List ℚ) ℚ
      (SymPlGH.prodBitEncoding coefficientBits fieldRows)
      fieldBits := by
  let input := SymPlGH.prodBitEncoding coefficientBits fieldRows
  have hfirst : FP (BitEncoding.ofLocal input) coefficientCode Prod.fst := by
    have h := FP.ofLocalProgram
      (projectFirst coefficientBits fieldRows)
    exact h.transportOutput (by intro _; rfl)
  have hsecond : FP (BitEncoding.ofLocal input) fieldCode.list Prod.snd := by
    have h := FP.ofLocalProgram
      (projectSecond coefficientBits fieldRows)
    exact h.comp (PlanarHom.SourceListRecode.fp_recode fieldCode)
  have h := (hfirst.pair hsecond).comp
    (fp_innerCoefficientRecover q)
  exact h.toLocalProgram fieldBits (by intro _; rfl)

/-- The inner recovery program recovers the Potts coefficients from the prepared answers. -/
@[simp] theorem canvasInnerRecoveryProgram_run
    (q : ℕ) (p : ℕ × PlanarHom.Complexity.MixedCode)
    (answers : List ℚ) :
    (canvasInnerRecoveryProgram q).run (p, answers) =
      PlanarHom.PottsCoefficientPrograms.recover q
        ((PlanarHom.PottsCoefficientPrograms.prepare p).1, answers) := rfl

end SymPlGH.GHStatement
