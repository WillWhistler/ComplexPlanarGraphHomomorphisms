module

public import SymPlGH.Problem.CaiChenSplit.CaiChenSplitLocalFreshPackets
public import SymPlGH.Problem.CaiChenSplit.CaiChenSplitLocalRayTableSource

/-!
# Ray table, fresh cache, and packets from one physical source

The physical source contains a support frame and a scalar exact at
its own split. The first controller prints a complete ray table;
the second builds its type cache; the class sweep prints occupied
packets. All table and cache certificates are erased from encodings.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The physical source of a split: ray table, fresh cache and packets. -/
abbrev SplitLocalPhysicalSource
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding) :=
  {source : (CheckedRawCSP L × ℕ) ×
      SplitLocalClassState d //
    IsValidPhysicalRayTableSource P L operation scalar
      source}

/-- The bit encoding of split-local physical sources. -/
noncomputable abbrev splitLocalPhysicalSourceEncoding
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding) :=
  BitEncoding.restrict
    (prodBitEncoding
      (prodBitEncoding
        (checkedRawCSPBitEncoding L) natBitEncoding)
      (physicalTypeSearchSourceEncoding d))
    (IsValidPhysicalRayTableSource P L operation scalar)

/-- Build the complete physical table, its cache, and occupied class
packets from one encoded ambient support-frame source. -/
noncomputable def sourceBuiltFreshPacketsProgramAt
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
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
    certifiedPhysicalRayTableSourceProgramAt P L hfinite
      default operation hmalTsev scalar scalarConstant
      exponent houtput rayReset
  exact (originalMarginalFreshPacketsProgramAt P L scalar
    default operation cacheReset classReset).comp
      (table.fanout frame)

section

variable {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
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

/-- The source-built fresh packets are the fresh packets of the certified ray table of the source
    together with its frame. -/
@[simp] theorem sourceBuiltFreshPacketsProgram_at_run
    (source : SplitLocalPhysicalSource P L operation scalar) :
    (sourceBuiltFreshPacketsProgramAt P L hfinite default
      operation hmalTsev scalar scalarConstant exponent
      houtput rayReset cacheReset classReset).run source =
      let table :=
        (certifiedPhysicalRayTableSourceProgramAt P L
          hfinite default operation hmalTsev scalar
          scalarConstant exponent houtput rayReset).run
            source
      (originalMarginalFreshPacketsProgramAt P L scalar
        default operation cacheReset classReset).run
          (table, source.val.2) := by
  simp [sourceBuiltFreshPacketsProgramAt,
    Program.comp_run, Program.fanout_run,
    Program.eraseSubtype_run, projectSecond_run]

end

end SymPlGH.Problem.CaiChen
