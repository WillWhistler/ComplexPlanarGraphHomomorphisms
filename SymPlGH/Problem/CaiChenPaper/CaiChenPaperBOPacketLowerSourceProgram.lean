module

public import SymPlGH.Problem.CaiChen.CaiChenCompletedRecordLowerSourceController
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOPacketLowerSource
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOFixedSplitRayTableSource

/-!
# Costed next physical source under paper BO

The packet-record reader prints the next split's physical support
source. Its proof-erased certificate records the exact lower scalar
and the preservation resources at that step.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The program printing the next physical source under the paper's purified BO hypothesis. -/
noncomputable def completedRecordLowerPhysicalSourceProgramOfPaperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (higherScalar lowerScalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L higherScalar)) d) :
    Program
      {retained : SplitLocalClassRetained P L higherScalar //
        IsValidCompletedRecordDescentAt P L
          higherScalar lowerScalar fallback operation
            retained}
      (SplitLocalPhysicalSource P L operation lowerScalar)
      (completedRecordDescentSourceEncoding P L
        higherScalar lowerScalar fallback operation)
      (splitLocalPhysicalSourceEncoding P L operation
        lowerScalar) := by
  let completed :=
    (completedHigherPacketRecordProgram P L higherScalar
      fallback operation reset).restrictInput
        (predicate := IsValidCompletedRecordDescentAt
          P L higherScalar lowerScalar fallback operation)
  let raw :=
    (packetRecordLowerRawSourceProgram P L fallback
      operation).comp completed
  apply raw.certifyOutput
  intro retained
  obtain ⟨hvalid, hpreservesClass, input, rowArity,
    suffix, hhigh, hbase, hlow, hpreservesLower,
    hscalarLower, hpreservesLowerSupport⟩ :=
    retained.property
  obtain ⟨hphysical, hcache, hclosed, hroot⟩ :=
    hvalid
  obtain ⟨_, _, hpreservesSupport, hlen,
    hrows, hframe⟩ := hphysical
  have hsource :=
    completedHigherPacketRecordProgram_lowerPhysicalSource_valid_of_paperBO
      P L lowerScalar hBO higherScalar fallback
      operation hmalTsev reset retained.val.1 input
      rowArity suffix hbase hhigh hlow hpreservesLower
      hpreservesSupport retained.val.2.1.1 hlen
      retained.val.2.1.2 hrows hframe retained.val.2.2
      hcache hclosed hroot hpreservesClass hscalarLower
      hpreservesLowerSupport
  dsimp only [raw, completed]
  rw [Program.comp_run, Program.restrictInput_run,
    packetRecordLowerRawSourceProgram_run]
  simp only [completedHigherPacketRecordProgram_run] at hsource ⊢
  simpa only [hbase] using hsource

/-- Under block orthogonality, the lower physical source program returns the lower raw source of
    the completed higher packet record. -/
@[simp] theorem completedRecordLowerPhysicalSourceProgram_run_val_of_paperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (higherScalar lowerScalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L higherScalar)) d)
    (retained : {retained :
        SplitLocalClassRetained P L higherScalar //
        IsValidCompletedRecordDescentAt P L
          higherScalar lowerScalar fallback operation
            retained}) :
    ((completedRecordLowerPhysicalSourceProgramOfPaperBO P L
      hBO higherScalar lowerScalar fallback
        operation hmalTsev reset).run retained).val =
      (packetRecordLowerRawSourceProgram P L fallback
        operation).run
          ((completedHigherPacketRecordProgram P L
            higherScalar fallback operation reset).run
              retained.val) := by
  rfl

/-- The certified next physical source feeds the source-built
adaptive ray-table controller. Its output is a complete table with
the lower scalar's exactness certificate. -/
noncomputable def completedRecordLowerRayTableProgramOfPaperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (higherScalar lowerScalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (classReset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L higherScalar)) d)
    (scalarConstant exponent : ℕ)
    (houtput : ∀ query :
      OriginalMarginalRowContext P L × Fin d,
      P.bitEncoding.size (lowerScalar.run query) ≤
        scalarConstant *
          ((prodBitEncoding
            (originalMarginalRowContextEncoding P L)
            (finBitEncoding d)).size query + 1) ^
          exponent)
    (rayReset : PublicAdaptivePhysicalFullState P L) :
    Program
      {retained : SplitLocalClassRetained P L higherScalar //
        IsValidCompletedRecordDescentAt P L
          higherScalar lowerScalar fallback operation
            retained}
      (ExactOriginalRaySource P L lowerScalar)
      (completedRecordDescentSourceEncoding P L
        higherScalar lowerScalar fallback operation)
      (exactOriginalRaySourceEncoding P L lowerScalar) :=
  (certifiedPhysicalRayTableSourceProgramAtOfPaperBO P L hBO
    fallback operation hmalTsev lowerScalar
      scalarConstant exponent houtput rayReset).comp
    (completedRecordLowerPhysicalSourceProgramOfPaperBO P L hBO
      higherScalar lowerScalar fallback operation hmalTsev
        classReset)

/-- Under block orthogonality the lower ray table program computes the lower ray table. -/
@[simp] theorem completedRecordLowerRayTableProgram_run_of_paperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (higherScalar lowerScalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (classReset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L higherScalar)) d)
    (scalarConstant exponent : ℕ)
    (houtput : ∀ query :
      OriginalMarginalRowContext P L × Fin d,
      P.bitEncoding.size (lowerScalar.run query) ≤
        scalarConstant *
          ((prodBitEncoding
            (originalMarginalRowContextEncoding P L)
            (finBitEncoding d)).size query + 1) ^
          exponent)
    (rayReset : PublicAdaptivePhysicalFullState P L)
    (retained : {retained :
        SplitLocalClassRetained P L higherScalar //
        IsValidCompletedRecordDescentAt P L
          higherScalar lowerScalar fallback operation
            retained}) :
    (completedRecordLowerRayTableProgramOfPaperBO P L hBO
      higherScalar lowerScalar fallback operation
        hmalTsev classReset scalarConstant exponent houtput
          rayReset).run retained =
      (certifiedPhysicalRayTableSourceProgramAtOfPaperBO P L hBO
        fallback operation hmalTsev lowerScalar
          scalarConstant exponent houtput rayReset).run
        ((completedRecordLowerPhysicalSourceProgramOfPaperBO P L
          hBO higherScalar lowerScalar fallback
            operation hmalTsev classReset).run retained) := by
  rfl


end SymPlGH.Problem.CaiChen
