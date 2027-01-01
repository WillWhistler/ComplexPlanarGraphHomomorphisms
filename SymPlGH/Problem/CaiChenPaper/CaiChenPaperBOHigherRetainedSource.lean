module

public import SymPlGH.Problem.CaiChen.CaiChenHigherRetainedSourceProgram
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOFixedSplitRayTableSource
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSplitLocalCache
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourceBuiltPacketValid

/-!
# Completed higher split retained under paper BO

The complete ray table and fresh type cache are printed from one
valid higher frame and retained for the next packet operation.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

set_option maxRecDepth 4096

/-- The program retaining the completed higher split under the paper's purified BO hypothesis. -/
noncomputable def sourceBuiltHigherRetainedProgramAtOfPaperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (scalarConstant exponent : ℕ)
    (houtput : ∀ input :
      OriginalMarginalRowContext P L × Fin d,
      P.bitEncoding.size (scalar.run input) ≤
        scalarConstant *
          ((prodBitEncoding
            (originalMarginalRowContextEncoding P L)
            (finBitEncoding d)).size input + 1) ^
          exponent)
    (rayReset : PublicAdaptivePhysicalFullState P L)
    (cacheReset : PhysicalTypeSearchFullState
      (ExactOriginalRaySource P L scalar) d) :
    Program
      (SplitLocalPhysicalSource P L operation scalar)
      (SplitLocalClassRetained P L scalar)
      (splitLocalPhysicalSourceEncoding P L operation scalar)
      (splitLocalClassRetainedEncoding P L scalar) := by
  let Base := prodBitEncoding
    (checkedRawCSPBitEncoding L) natBitEncoding
  let Frame := physicalTypeSearchSourceEncoding d
  let Raw := prodBitEncoding Base Frame
  let In := splitLocalPhysicalSourceEncoding P L operation scalar
  let sourceRaw : Program _ _ In Raw :=
    Program.eraseSubtype Raw
      (IsValidPhysicalRayTableSource P L operation scalar)
  let frame : Program _ (SplitLocalClassState d) In Frame :=
    (projectSecond Base Frame).comp sourceRaw
  let table := certifiedPhysicalRayTableSourceProgramAtOfPaperBO
    P L hBO fallback operation hmalTsev scalar
      scalarConstant exponent houtput rayReset
  let tableAndFrame := table.fanout frame
  let cache := (originalMarginalFreshTypeCacheProgramAt
    P L scalar fallback operation cacheReset).comp
      tableAndFrame
  exact table.fanout (frame.fanout cache)

/-- Under block orthogonality the retained source program computes the higher retained source. -/
@[simp] theorem sourceBuiltHigherRetainedProgram_at_run_of_paperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (scalarConstant exponent : ℕ)
    (houtput : ∀ input :
      OriginalMarginalRowContext P L × Fin d,
      P.bitEncoding.size (scalar.run input) ≤
        scalarConstant *
          ((prodBitEncoding
            (originalMarginalRowContextEncoding P L)
            (finBitEncoding d)).size input + 1) ^
          exponent)
    (rayReset : PublicAdaptivePhysicalFullState P L)
    (cacheReset : PhysicalTypeSearchFullState
      (ExactOriginalRaySource P L scalar) d)
    (source : SplitLocalPhysicalSource P L operation scalar) :
    (sourceBuiltHigherRetainedProgramAtOfPaperBO P L hBO fallback
      operation hmalTsev scalar scalarConstant exponent houtput
      rayReset cacheReset).run source =
      let table :=
        (certifiedPhysicalRayTableSourceProgramAtOfPaperBO P L hBO
          fallback operation hmalTsev scalar scalarConstant
          exponent houtput rayReset).run source
      (table, (source.val.2,
        (originalMarginalFreshTypeCacheProgramAt P L scalar
          fallback operation cacheReset).run
            (table, source.val.2))) := by
  rfl

/-- The printed completed source retains the checked CSP and
suffix of the supplied higher support frame. -/
theorem sourceBuiltHigherRetainedProgram_at_base_of_paperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (scalarConstant exponent : ℕ)
    (houtput : ∀ input :
      OriginalMarginalRowContext P L × Fin d,
      P.bitEncoding.size (scalar.run input) ≤
        scalarConstant *
          ((prodBitEncoding
            (originalMarginalRowContextEncoding P L)
            (finBitEncoding d)).size input + 1) ^
          exponent)
    (rayReset : PublicAdaptivePhysicalFullState P L)
    (cacheReset : PhysicalTypeSearchFullState
      (ExactOriginalRaySource P L scalar) d)
    (source : SplitLocalPhysicalSource P L operation scalar) :
    ((sourceBuiltHigherRetainedProgramAtOfPaperBO P L hBO fallback
      operation hmalTsev scalar scalarConstant exponent houtput
      rayReset cacheReset).run source).1.val.val.1 =
        source.val.1 := by
  rw [sourceBuiltHigherRetainedProgram_at_run_of_paperBO]
  rw [certifiedPhysicalRayTableSourceProgram_at_run_val_of_paperBO]
  exact certifiedPhysicalRayTableSourceProgram_base_of_paperBO P L
    hBO fallback operation hmalTsev scalar
    scalarConstant exponent houtput rayReset source


/-- Under block orthogonality, the higher retained program produces valid output. -/
theorem sourceBuiltHigherRetainedProgram_at_valid_of_paperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (scalarConstant exponent : ℕ)
    (houtput : ∀ input :
      OriginalMarginalRowContext P L × Fin d,
      P.bitEncoding.size (scalar.run input) ≤
        scalarConstant *
          ((prodBitEncoding
            (originalMarginalRowContextEncoding P L)
            (finBitEncoding d)).size input + 1) ^
          exponent)
    (rayReset : PublicAdaptivePhysicalFullState P L)
    (cacheReset : PhysicalTypeSearchFullState
      (ExactOriginalRaySource P L scalar) d)
    (classReset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L scalar)) d)
    (source : SplitLocalPhysicalSource P L operation scalar) :
    let retained :=
      (sourceBuiltHigherRetainedProgramAtOfPaperBO P L
        hBO fallback operation hmalTsev scalar
        scalarConstant exponent houtput rayReset
        cacheReset).run source
    IsValidOriginalMarginalPhysicalRecordAt P L operation
      scalar fallback (retained.1.val, retained.2) := by
  have hvalid :=
    sourceBuiltCompletedPacketRecordProgram_at_valid_of_paperBO
      P L hBO fallback operation hmalTsev scalar
        scalarConstant exponent houtput rayReset cacheReset
        classReset source
  simpa only [sourceBuiltHigherRetainedProgram_at_run_of_paperBO,
    sourceBuiltCompletedPacketRecordProgram_at_of_paperBO_run,
    completedHigherPacketRecordProgram_run] using hvalid

end SymPlGH.Problem.CaiChen
