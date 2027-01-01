module

public import SymPlGH.Problem.CaiChen.CaiChenUniformPhysicalStack
public import SymPlGH.Problem.CaiChenSplit.CaiChenSplitLocalFreshTypeCache
public import SymPlGH.Problem.CaiChenSplit.CaiChenSplitLocalRayTableSource
public import SymPlGH.Problem.CaiChenSplit.CaiChenSplitLocalSourceBuiltPackets

/-!
# Source-built physical record at one marginal split

The input physically contains a valid ambient support frame and an
exact scalar client at its split. Ray discovery prints a complete
table, then type search prints a fresh cache for that table. The
output record erases the scalar-specific source certificate and
retains every physical bit.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Construct the ray table, support frame, and fresh type cache as
one scalar-independent physical record. The scalar output cap remains
an explicit resource for the table controller. -/
noncomputable def sourceBuiltOriginalMarginalPhysicalRecordProgramAt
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
      (ExactOriginalRaySource P L scalar) d) :
    Program
      (SplitLocalPhysicalSource P L operation scalar)
      (OriginalMarginalPhysicalRecord P L)
      (splitLocalPhysicalSourceEncoding P L operation scalar)
      (originalMarginalPhysicalRecordEncoding P L) := by
  let Base := prodBitEncoding
    (checkedRawCSPBitEncoding L) natBitEncoding
  let Frame := physicalTypeSearchSourceEncoding d
  let Raw := prodBitEncoding Base Frame
  let In := splitLocalPhysicalSourceEncoding P L
    operation scalar
  let sourceRaw : Program _ _ In Raw :=
    Program.eraseSubtype Raw
      (IsValidPhysicalRayTableSource P L operation scalar)
  let frame : Program _ (SplitLocalClassState d) In Frame :=
    (projectSecond Base Frame).comp sourceRaw
  let table := certifiedPhysicalRayTableSourceProgramAt
    P L hfinite default operation hmalTsev scalar
      scalarConstant exponent houtput rayReset
  let tableAndFrame := table.fanout frame
  let cache := (originalMarginalFreshTypeCacheProgramAt
    P L scalar default operation cacheReset).comp
      tableAndFrame
  let rawTable :=
    (Program.eraseSubtype (originalRaySourceEncoding P L)
      (HasExactOriginalRayScalar P L scalar)).comp table
  exact rawTable.fanout (frame.fanout cache)

/-- The physical record program computes the source-built physical record at a marginal split. -/
@[simp] theorem sourceBuiltOriginalMarginalPhysicalRecordProgram_at_run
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
    (source : SplitLocalPhysicalSource P L operation scalar) :
    (sourceBuiltOriginalMarginalPhysicalRecordProgramAt
      P L hfinite default operation hmalTsev scalar
        scalarConstant exponent houtput rayReset cacheReset).run
        source =
      let table :=
        (certifiedPhysicalRayTableSourceProgramAt
          P L hfinite default operation hmalTsev scalar
          scalarConstant exponent houtput rayReset).run source
      (table.val, (source.val.2,
        (originalMarginalFreshTypeCacheProgramAt
          P L scalar default operation cacheReset).run
            (table, source.val.2))) := by
  rfl

end SymPlGH.Problem.CaiChen
