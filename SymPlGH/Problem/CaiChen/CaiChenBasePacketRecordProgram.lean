module

public import SymPlGH.Problem.CaiChen.CaiChenBasePhysicalSourceProgram
public import SymPlGH.Problem.CaiChenSource.CaiChenSourceBuiltPacketRecordExactRows
public import SymPlGH.Problem.CaiChen.CaiChenValidPacketStack
public import SymPlGH.Complexity.Structured.FramedListSingleton

/-!
# Suffix-zero packet from the public CSP source

The terminal scalar, public Mal'tsev support frame, complete ray
table, fresh cache and class sweep form one standard-TM2 packet
printer. Class-fiber preservation is a mathematical premise for its
exact-row theorem, not a runtime witness.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP

/-- The program printing the suffix-zero packet record of a public CSP source. -/
noncomputable def basePacketRecordProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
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
  (sourceBuiltCompletedPacketRecordProgramAt P L hfinite
    fallback operation hmalTsev
    (terminalMarginalScalarProgram P L fallback)
    scalarConstant exponent houtput rayReset cacheReset
    classReset).comp
      (basePhysicalSourceProgram P L operation hmalTsev
        tables fallback)

/-- The program printing the suffix-zero packet stack of a public CSP source. -/
noncomputable def basePacketStackProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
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
      (basePacketRecordProgram P L hfinite fallback
        operation hmalTsev tables scalarConstant exponent
          houtput rayReset cacheReset classReset)

/-- Class closure required for the public zero-suffix packet. The
table here is the actual table printed from the public source. -/
def BasePacketRayClassPreserved
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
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
    (input : BasePacketInput L) : Prop :=
  ∀ classId : Fin d,
    PreservesRelation operation
      (OriginalMarginalRayClassFiber P L
        (terminalMarginalScalarProgram P L fallback)
        fallback
        ((certifiedPhysicalRayTableSourceProgramAt P L
          hfinite fallback operation hmalTsev
          (terminalMarginalScalarProgram P L fallback)
          scalarConstant exponent houtput rayReset).run
            ((basePhysicalSourceProgram P L operation
              hmalTsev tables fallback).run input)).val
                classId)

/-- The base packet stack program returns the one-element stack whose only packet is the base
    packet record of the input. -/
@[simp] theorem basePacketStackProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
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
    (basePacketStackProgram P L hfinite fallback operation
      hmalTsev tables scalarConstant exponent houtput
        rayReset cacheReset classReset).run input =
      [(basePacketRecordProgram P L hfinite fallback
        operation hmalTsev tables scalarConstant exponent
          houtput rayReset cacheReset classReset).run input] := by
  simp [basePacketStackProgram]

/-- The base packet record program produces exact rows. -/
theorem basePacketRecordProgram_hasExactRows
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (certificate : FiniteTypeStructuralCertificate P L)
    (hfinite : L.FiniteFrameAt (d * d))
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
    (input : BasePacketInput L)
    (hpreservesClass : BasePacketRayClassPreserved P L
      hfinite fallback operation hmalTsev tables
      scalarConstant exponent houtput rayReset input) :
    HasExactOriginalMarginalPacketRecordAt P L fallback
      operation input.val 0
      ((basePacketRecordProgram P L hfinite fallback
        operation hmalTsev tables scalarConstant exponent
          houtput rayReset cacheReset classReset).run input) := by
  change HasExactOriginalMarginalPacketRecordAt P L
    fallback operation input.val 0
      ((sourceBuiltCompletedPacketRecordProgramAt P L
        hfinite fallback operation hmalTsev
        (terminalMarginalScalarProgram P L fallback)
        scalarConstant exponent houtput rayReset cacheReset
          classReset).run
            ((basePhysicalSourceProgram P L operation
              hmalTsev tables fallback).run input))
  apply sourceBuiltCompletedPacketRecordProgram_at_hasExactRows
    P L certificate hfinite fallback operation hmalTsev
      (terminalMarginalScalarProgram P L fallback)
      scalarConstant exponent houtput rayReset cacheReset
      classReset _
  · simpa only [basePhysicalSourceProgram_run_val]
      using basePacketInput_positive P L input
  · exact hpreservesClass
  · simp

end SymPlGH.Problem.CaiChen
