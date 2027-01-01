module

public import SymPlGH.Problem.CaiChen.CaiChenPacketRecordLowerSourceProgram

/-!
# Proof-erased lower source from a completed packet record

The input certificate supplies the resource hypotheses needed for
one descending split. Its payload is erased; the standard machine
prints the next base, markers, and support frame from physical data.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Exact one-step resources for a completed packet record. The
lower scalar can differ from the scalar at the stored higher split. -/
def IsValidCompletedRecordDescentAt
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (higherScalar lowerScalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (retained : SplitLocalClassRetained P L higherScalar) : Prop :=
  IsValidOriginalMarginalPhysicalRecordAt P L operation
    higherScalar fallback
      (retained.1.val, retained.2) ∧
  (∀ classId : Fin d,
    PreservesRelation operation
      (OriginalMarginalRayClassFiber P L higherScalar
        fallback retained.1.val classId)) ∧
  ∃ (input : CheckedRawCSP L) (rowArity suffix : ℕ)
      (hhigh : ((rowArity + 1) + 1) + suffix =
        input.val.variableCount),
    retained.1.val.val.1 = (input, suffix) ∧
    (rowArity + 1) + (suffix + 1) =
      input.val.variableCount ∧
    PreservesRelation operation
      (fun pre : Fin (rowArity + 1) → Fin d =>
        sumLastRow P
          (input.val.nonplanarMarginal L input.property
            ((rowArity + 1) + 1) suffix hhigh)
          pre ≠ 0) ∧
    IsExactOriginalMarginalScalarAt P L lowerScalar
      (input, suffix + 1) ∧
    PreservesRelation operation
      (OriginalMarginalRowSupported P L
        (input, suffix + 1))

/-- The bit encoding of descent sources from completed packet records. -/
noncomputable abbrev completedRecordDescentSourceEncoding
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (higherScalar lowerScalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :=
  BitEncoding.restrict
    (splitLocalClassRetainedEncoding P L higherScalar)
    (IsValidCompletedRecordDescentAt P L
      higherScalar lowerScalar fallback operation)

/-- Print a certified lower physical source by standard TM2
programs. The proof-erased input records the exact split resources. -/
noncomputable def completedRecordLowerPhysicalSourceProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (certificate : FiniteTypeStructuralCertificate P L)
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
    completedHigherPacketRecordProgram_lowerPhysicalSource_valid
      P L lowerScalar certificate higherScalar fallback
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

/-- The lower source program returns the lower physical source of a completed packet record. -/
@[simp] theorem completedRecordLowerPhysicalSourceProgram_run_val
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (certificate : FiniteTypeStructuralCertificate P L)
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
    ((completedRecordLowerPhysicalSourceProgram P L
      certificate higherScalar lowerScalar fallback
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
noncomputable def completedRecordLowerRayTableProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (certificate : FiniteTypeStructuralCertificate P L)
    (hfinite : L.FiniteFrameAt (d * d))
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
  (certifiedPhysicalRayTableSourceProgramAt P L hfinite
    fallback operation hmalTsev lowerScalar
      scalarConstant exponent houtput rayReset).comp
    (completedRecordLowerPhysicalSourceProgram P L certificate
      higherScalar lowerScalar fallback operation hmalTsev
        classReset)

/-- The lower ray table program computes the lower ray table. -/
@[simp] theorem completedRecordLowerRayTableProgram_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (certificate : FiniteTypeStructuralCertificate P L)
    (hfinite : L.FiniteFrameAt (d * d))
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
    (completedRecordLowerRayTableProgram P L certificate
      hfinite higherScalar lowerScalar fallback operation
        hmalTsev classReset scalarConstant exponent houtput
          rayReset).run retained =
      (certifiedPhysicalRayTableSourceProgramAt P L hfinite
        fallback operation hmalTsev lowerScalar
          scalarConstant exponent houtput rayReset).run
        ((completedRecordLowerPhysicalSourceProgram P L
          certificate higherScalar lowerScalar fallback
            operation hmalTsev classReset).run retained) := by
  rfl

end SymPlGH.Problem.CaiChen
