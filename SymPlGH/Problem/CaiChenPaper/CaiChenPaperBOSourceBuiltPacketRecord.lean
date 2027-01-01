module

public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOFixedSplitRayTableSource
public import SymPlGH.Problem.CaiChen.CaiChenUniformPacketRecord

/-!
# One completed packet record under paper BO

The printer runs physical ray discovery, then the fresh type cache
on exactly that table, then the tagged class sweep. Its runtime
input is a checked split and ambient support frame.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured


/-- Print the full packet record from one valid physical split. -/
noncomputable def sourceBuiltCompletedPacketRecordProgramAtOfPaperBO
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
        (ExactOriginalRaySource P L scalar)) d) :
    Program (SplitLocalPhysicalSource P L operation scalar)
      (OriginalMarginalPacketRecord P L)
      (splitLocalPhysicalSourceEncoding P L
        operation scalar)
      (originalMarginalPacketRecordEncoding P L) := by
  let Base := prodBitEncoding
    (checkedRawCSPBitEncoding L) natBitEncoding
  let Frame := physicalTypeSearchSourceEncoding d
  let Raw := prodBitEncoding Base Frame
  let In := splitLocalPhysicalSourceEncoding P L
    operation scalar
  let raw : Program _ _ In Raw :=
    Program.eraseSubtype Raw
      (IsValidPhysicalRayTableSource P L operation scalar)
  let frame : Program _ (SplitLocalClassState d) In Frame :=
    (projectSecond Base Frame).comp raw
  let table := certifiedPhysicalRayTableSourceProgramAtOfPaperBO
    P L hBO fallback operation hmalTsev scalar
      scalarConstant exponent houtput rayReset
  let tableFrame := table.fanout frame
  let cache := (originalMarginalFreshTypeCacheProgramAt
    P L scalar fallback operation cacheReset).comp
      tableFrame
  let retained : Program _
      (SplitLocalClassRetained P L scalar) In
      (splitLocalClassRetainedEncoding P L scalar) :=
    table.fanout (frame.fanout cache)
  exact (completedHigherPacketRecordProgram P L scalar
    fallback operation classReset).comp retained

/-- Under the paper's Block Orthogonality, the packet record program computes the completed packet
    record. -/
@[simp] theorem sourceBuiltCompletedPacketRecordProgram_at_of_paperBO_run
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
    let table :=
      (certifiedPhysicalRayTableSourceProgramAtOfPaperBO P L
        hBO fallback operation hmalTsev scalar
        scalarConstant exponent houtput rayReset).run source
    let cache :=
      (originalMarginalFreshTypeCacheProgramAt P L scalar
        fallback operation cacheReset).run
          (table, source.val.2)
    let retained : SplitLocalClassRetained P L scalar :=
      (table, (source.val.2, cache))
    (sourceBuiltCompletedPacketRecordProgramAtOfPaperBO P L hBO
      fallback operation hmalTsev scalar scalarConstant
      exponent houtput rayReset cacheReset classReset).run
        source =
      (completedHigherPacketRecordProgram P L scalar
        fallback operation classReset).run retained := by
  rfl

end SymPlGH.Problem.CaiChen
