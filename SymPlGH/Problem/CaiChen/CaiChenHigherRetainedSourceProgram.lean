module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourceBuiltPhysicalRecordValid
public import SymPlGH.Problem.CaiChen.CaiChenCompletedHigherScalarSuccessorTrace
public import SymPlGH.Problem.CaiChen.CaiChenHigherClassPacketStatefulSource
/-!
# A completed higher source built from the prior scalar

The table and cache for one split are constructed from an actual
support frame and a scalar exact at that split. The resulting
program returns the completed source needed by the one-query
successor. It does not contain a scalar client for the next suffix.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

set_option maxRecDepth 4096

/-- Print the complete ray table and fresh type cache from one
certified higher support frame, retaining the higher scalar's
proof-erased exactness certificate. -/
noncomputable def sourceBuiltHigherRetainedProgramAt
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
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
  let table := certifiedPhysicalRayTableSourceProgramAt
    P L hfinite fallback operation hmalTsev scalar
      scalarConstant exponent houtput rayReset
  let tableAndFrame := table.fanout frame
  let cache := (originalMarginalFreshTypeCacheProgramAt
    P L scalar fallback operation cacheReset).comp
      tableAndFrame
  exact table.fanout (frame.fanout cache)

/-- The retained source program computes the higher retained source. -/
@[simp] theorem sourceBuiltHigherRetainedProgram_at_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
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
    (sourceBuiltHigherRetainedProgramAt P L hfinite fallback
      operation hmalTsev scalar scalarConstant exponent houtput
      rayReset cacheReset).run source =
      let table :=
        (certifiedPhysicalRayTableSourceProgramAt P L hfinite
          fallback operation hmalTsev scalar scalarConstant
          exponent houtput rayReset).run source
      (table, (source.val.2,
        (originalMarginalFreshTypeCacheProgramAt P L scalar
          fallback operation cacheReset).run
            (table, source.val.2))) := by
  rfl

/-- The printed completed source retains the checked CSP and
suffix of the supplied higher support frame. -/
theorem sourceBuiltHigherRetainedProgram_at_base
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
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
    ((sourceBuiltHigherRetainedProgramAt P L hfinite fallback
      operation hmalTsev scalar scalarConstant exponent houtput
      rayReset cacheReset).run source).1.val.val.1 =
        source.val.1 := by
  rw [sourceBuiltHigherRetainedProgram_at_run]
  exact certifiedPhysicalRayTableSourceProgram_base P L
    hfinite fallback operation hmalTsev scalar
    scalarConstant exponent houtput rayReset source

/-- The completed source's physical fields satisfy the checked
support-frame and fresh-cache predicates. No scalar at the next
suffix appears in this theorem. -/
theorem sourceBuiltHigherRetainedProgram_at_valid
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (certificate : FiniteTypeStructuralCertificate P L)
    (hfinite : L.FiniteFrameAt (d * d))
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
    let retained :=
      (sourceBuiltHigherRetainedProgramAt P L hfinite fallback
        operation hmalTsev scalar scalarConstant exponent
          houtput rayReset cacheReset).run source
    IsValidOriginalMarginalPhysicalRecordAt P L operation
      scalar fallback (retained.1.val, retained.2) := by
  have hvalid :=
    sourceBuiltOriginalMarginalPhysicalRecordProgram_at_valid
      P L certificate hfinite fallback operation hmalTsev
        scalar scalarConstant exponent houtput rayReset
          cacheReset source
  simpa only [sourceBuiltHigherRetainedProgram_at_run,
    sourceBuiltOriginalMarginalPhysicalRecordProgram_at_run]
    using hvalid

end SymPlGH.Problem.CaiChen
