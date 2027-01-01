module

public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOFixedSplitRayTableSource
public import SymPlGH.Problem.CaiChenSplit.CaiChenSplitLocalSourceBuiltPackets

/-!
# Source-built split-local packet printer under paper BO

A proof-erased valid frame source and its exact scalar client print a
complete ray table, exact cache and occupied class packets. The
program retains the same physical bytes as the finite-frame version.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The split-local fresh packet printer under the paper's purified BO hypothesis. -/
noncomputable def sourceBuiltFreshPacketsProgramAtOfPaperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (default : Fin d)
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
    Program
      (SplitLocalPhysicalSource P L operation scalar)
      (List (List P.K × SplitLocalClassState d))
      (splitLocalPhysicalSourceEncoding P L operation scalar)
      (listBitEncoding
        (prodBitEncoding (listBitEncoding P.bitEncoding)
          (splitLocalClassStateEncoding d))) := by
  let Base := prodBitEncoding
    (checkedRawCSPBitEncoding L) natBitEncoding
  let Frame := physicalTypeSearchSourceEncoding d
  let Raw := prodBitEncoding Base Frame
  let In := splitLocalPhysicalSourceEncoding P L
    operation scalar
  let raw : Program _ _ In Raw :=
    Program.eraseSubtype Raw
      (IsValidPhysicalRayTableSource P L operation scalar)
  let frame : Program _ (SplitLocalClassState d) In
      Frame := (projectSecond Base Frame).comp raw
  let table : Program _ (ExactOriginalRaySource P L scalar)
      In (exactOriginalRaySourceEncoding P L scalar) :=
    certifiedPhysicalRayTableSourceProgramAtOfPaperBO P L hBO
      default operation hmalTsev scalar scalarConstant
      exponent houtput rayReset
  exact (originalMarginalFreshPacketsProgramAt P L scalar
    default operation cacheReset classReset).comp
      (table.fanout frame)

section

variable {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (default : Fin d)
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

/-- Under block orthogonality, the fresh packets program runs the fresh packets program on the
    certified ray table of the source. -/
@[simp] theorem sourceBuiltFreshPacketsProgram_at_run_of_paperBO
    (source : SplitLocalPhysicalSource P L operation scalar) :
    (sourceBuiltFreshPacketsProgramAtOfPaperBO P L hBO default
      operation hmalTsev scalar scalarConstant exponent
      houtput rayReset cacheReset classReset).run source =
      let table :=
        (certifiedPhysicalRayTableSourceProgramAtOfPaperBO P L
          hBO default operation hmalTsev scalar
          scalarConstant exponent houtput rayReset).run
            source
      (originalMarginalFreshPacketsProgramAt P L scalar
        default operation cacheReset classReset).run
          (table, source.val.2) := by
  simp [sourceBuiltFreshPacketsProgramAtOfPaperBO,
    Program.comp_run, Program.fanout_run,
    Program.eraseSubtype_run, projectSecond_run]

end

end SymPlGH.Problem.CaiChen
