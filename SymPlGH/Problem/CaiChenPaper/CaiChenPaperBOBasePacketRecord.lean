module

public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourceBuiltPacketValid
public import SymPlGH.Problem.CaiChen.CaiChenBasePhysicalSourceProgram
public import SymPlGH.Problem.CaiChen.CaiChenStackIndexedPacket
public import SymPlGH.Complexity.Structured.FramedListSingleton

/-!
# Suffix-zero packet from a public BO source

The standard packet printer starts with the public Mal'tsev support
frame and the exact terminal scalar. It stores the resulting table,
cache, and class entries as ordinary physical bytes.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

/-- The suffix-zero packet record program under the paper's purified BO hypothesis. -/
noncomputable def basePacketRecordProgramOfPaperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (tables : MalTsevPaletteTables L operation)
    (scalarConstant exponent : ℕ)
    (houtput : ∀ query :
      OriginalMarginalRowContext P L × Fin d,
      P.bitEncoding.size
        ((terminalMarginalScalarProgram P L fallback).run
          query) ≤
        scalarConstant *
          ((prodBitEncoding
            (originalMarginalRowContextEncoding P L)
            (finBitEncoding d)).size query + 1) ^ exponent)
    (rayReset : PublicAdaptivePhysicalFullState P L)
    (cacheReset : PhysicalTypeSearchFullState
      (ExactOriginalRaySource P L
        (terminalMarginalScalarProgram P L fallback)) d)
    (classReset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L
          (terminalMarginalScalarProgram P L fallback))) d) :
    Program (BasePacketInput L)
      (OriginalMarginalPacketRecord P L)
      (basePacketInputEncoding L)
      (originalMarginalPacketRecordEncoding P L) :=
  (sourceBuiltCompletedPacketRecordProgramAtOfPaperBO P L
    hBO fallback operation hmalTsev
    (terminalMarginalScalarProgram P L fallback)
    scalarConstant exponent houtput rayReset cacheReset
    classReset).comp
      (basePhysicalSourceProgram P L operation hmalTsev
        tables fallback)

/-- The suffix-zero packet stack program under the paper's purified BO hypothesis. -/
noncomputable def basePacketStackProgramOfPaperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (tables : MalTsevPaletteTables L operation)
    (scalarConstant exponent : ℕ)
    (houtput : ∀ query :
      OriginalMarginalRowContext P L × Fin d,
      P.bitEncoding.size
        ((terminalMarginalScalarProgram P L fallback).run
          query) ≤
        scalarConstant *
          ((prodBitEncoding
            (originalMarginalRowContextEncoding P L)
            (finBitEncoding d)).size query + 1) ^ exponent)
    (rayReset : PublicAdaptivePhysicalFullState P L)
    (cacheReset : PhysicalTypeSearchFullState
      (ExactOriginalRaySource P L
        (terminalMarginalScalarProgram P L fallback)) d)
    (classReset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L
          (terminalMarginalScalarProgram P L fallback))) d) :
    Program (BasePacketInput L)
      (OriginalMarginalPacketStack P L)
      (basePacketInputEncoding L)
      (originalMarginalPacketStackEncoding P L) :=
  (singletonFramedList
    (originalMarginalPacketRecordEncoding P L)).comp
      (basePacketRecordProgramOfPaperBO P L hBO fallback
        operation hmalTsev tables scalarConstant exponent
          houtput rayReset cacheReset classReset)

/-- Under the paper's Block Orthogonality, the base packet stack program returns the one-element
    stack whose only packet is the base packet record of the input. -/
@[simp] theorem basePacketStackProgram_of_paperBO_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (tables : MalTsevPaletteTables L operation)
    (scalarConstant exponent : ℕ)
    (houtput : ∀ query :
      OriginalMarginalRowContext P L × Fin d,
      P.bitEncoding.size
        ((terminalMarginalScalarProgram P L fallback).run
          query) ≤
        scalarConstant *
          ((prodBitEncoding
            (originalMarginalRowContextEncoding P L)
            (finBitEncoding d)).size query + 1) ^ exponent)
    (rayReset : PublicAdaptivePhysicalFullState P L)
    (cacheReset : PhysicalTypeSearchFullState
      (ExactOriginalRaySource P L
        (terminalMarginalScalarProgram P L fallback)) d)
    (classReset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L
          (terminalMarginalScalarProgram P L fallback))) d)
    (input : BasePacketInput L) :
    (basePacketStackProgramOfPaperBO P L hBO fallback
      operation hmalTsev tables scalarConstant exponent
        houtput rayReset cacheReset classReset).run input =
      [(basePacketRecordProgramOfPaperBO P L hBO fallback
        operation hmalTsev tables scalarConstant exponent
          houtput rayReset cacheReset classReset).run input] := by
  simp [basePacketStackProgramOfPaperBO]

end SymPlGH.Problem.CaiChen
