module

public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourceBuiltPacketValid
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOFixedSplitPacketSemantics
public import SymPlGH.Problem.CaiChen.CaiChenHigherClassPacketFromSweep
public import SymPlGH.Problem.CaiChen.CaiChenValidPacketRecord

/-!
# Exact rows in a source-built paper-BO packet

The costed table, cache, and tagged sweep print the original
marginal packet equations at the represented split.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Under block orthogonality the higher class sweep gives a physical family. -/
theorem originalMarginalHigherClassSweepProgram_at_isPhysicalFamily_of_paperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L scalar)) d)
    (source : ExactOriginalRaySource P L scalar)
    (hpositive : 0 <
      originalMarginalPrefixArity P L source.val.val.1)
    (hpreservesSupport : PreservesRelation operation
      (OriginalMarginalRowSupported P L
        source.val.val.1))
    (markers : List Unit)
    (hlen : markers.length =
      originalMarginalPrefixArity P L source.val.val.1)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows,
      row.length =
        originalMarginalPrefixArity P L source.val.val.1)
    (hframe : MalTsevFrame
      (OriginalMarginalRowSupported P L
        source.val.val.1)
      (fun tuple => List.ofFn tuple ∈ rows))
    (cache : List (List (List (Fin d))))
    (hcache : IsFaithfulPhysicalTypeCache
      (OriginalMarginalRowSupported P L
        source.val.val.1)
      (suppliedRayClassLabel P
        (prodBitEncoding (checkedRawCSPBitEncoding L)
          natBitEncoding)
        (originalMarginalCoordinateRowProgram P L scalar)
        fallback source.val) cache)
    (hclosed : IsSuccessorClosedTypeList
      (OriginalMarginalRowSupported P L
        source.val.val.1)
      (suppliedRayClassLabel P
        (prodBitEncoding (checkedRawCSPBitEncoding L)
          natBitEncoding)
        (originalMarginalCoordinateRowProgram P L scalar)
        fallback source.val)
      (physicalKnownTypes cache))
    (hroot : physicalKnownTypes cache
      ⟨0, Nat.zero_lt_succ
        (originalMarginalPrefixArity P L
          source.val.val.1)⟩ =
      levelTypes
        (OriginalMarginalRowSupported P L
          source.val.val.1)
        (suppliedRayClassLabel P
          (prodBitEncoding (checkedRawCSPBitEncoding L)
            natBitEncoding)
          (originalMarginalCoordinateRowProgram P L scalar)
          fallback source.val) 0)
    (hpreservesClass : ∀ classId : Fin d,
      PreservesRelation operation
        (OriginalMarginalRayClassFiber P L scalar fallback
          source.val classId)) :
    let packet := originalMarginalHigherPacketAt
      P L scalar fallback source.val
        source.property.1 source.property.2
    let entries :=
      (originalMarginalHigherClassSweepProgramAt
        P L scalar fallback operation reset).run
          (source, ((markers, rows), cache))
    IsPhysicalHigherClassEntryFamily
      P (originalSplitMarginal P L source.val.val.1
        source.property.1) packet operation entries := by
  dsimp only
  obtain ⟨hentry, hcover⟩ :=
    originalMarginalHigherClassSweepProgram_at_properties_of_paperBO
      P L hBO scalar fallback operation hmalTsev
      reset source hpositive hpreservesSupport markers hlen
      rows hrows hframe cache hcache hclosed hroot
      hpreservesClass
  refine ⟨?_, hcover, ?_⟩
  · intro entry hmem
    obtain ⟨hvector, hmarkers, hrowLengths, _,
        hpreserves, hclassFrame, _⟩ := hentry entry hmem
    exact ⟨hvector, hmarkers, hrowLengths,
      hpreserves, hclassFrame⟩
  · intro pre classId hlabel
    exact originalMarginalHigherPacket_at_vector_ne_zero_of_label
      P L scalar fallback source pre classId hlabel


/-- Under block orthogonality, the completed packet record has exact rows. -/
theorem sourceBuiltCompletedPacketRecordProgram_at_hasExactRows_of_paperBO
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
    (houtput : ∀ query :
      OriginalMarginalRowContext P L × Fin d,
      P.bitEncoding.size (scalar.run query) ≤
        scalarConstant *
          ((prodBitEncoding
            (originalMarginalRowContextEncoding P L)
            (finBitEncoding d)).size query + 1) ^
          exponent)
    (rayReset : PublicAdaptivePhysicalFullState P L)
    (cacheReset : PhysicalTypeSearchFullState
      (ExactOriginalRaySource P L scalar) d)
    (classReset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (ExactOriginalRaySource P L scalar)) d)
    (source : SplitLocalPhysicalSource P L operation scalar)
    (hpositive : 0 <
      originalMarginalPrefixArity P L source.val.1)
    (hpreservesClass : ∀ classId : Fin d,
      PreservesRelation operation
        (OriginalMarginalRayClassFiber P L scalar fallback
          ((certifiedPhysicalRayTableSourceProgramAtOfPaperBO P L
            hBO fallback operation hmalTsev scalar
            scalarConstant exponent houtput rayReset).run
              source).val classId))
    (input : CheckedRawCSP L) (index : ℕ)
    (hbase : source.val.1 = (input, index)) :
    HasExactOriginalMarginalPacketRecordAt P L fallback
      operation input index
        ((sourceBuiltCompletedPacketRecordProgramAtOfPaperBO P L
          hBO fallback operation hmalTsev scalar
            scalarConstant exponent houtput rayReset
              cacheReset classReset).run source) := by
  let table :=
    (certifiedPhysicalRayTableSourceProgramAtOfPaperBO P L hBO
      fallback operation hmalTsev scalar scalarConstant
      exponent houtput rayReset).run source
  let cache :=
    (originalMarginalFreshTypeCacheProgramAt P L scalar
      fallback operation cacheReset).run
        (table, source.val.2)
  have htableBase : table.val.val.1 = source.val.1 := by
    dsimp only [table]
    rw [certifiedPhysicalRayTableSourceProgram_at_run_val_of_paperBO]
    exact certifiedPhysicalRayTableSourceProgram_base_of_paperBO
      P L hBO fallback operation hmalTsev scalar
        scalarConstant exponent houtput rayReset source
  have hvalid :=
    sourceBuiltCompletedPacketRecordProgram_at_valid_of_paperBO
      P L hBO fallback operation hmalTsev
      scalar scalarConstant exponent houtput rayReset
        cacheReset classReset source
  rw [sourceBuiltCompletedPacketRecordProgram_at_of_paperBO_run,
    completedHigherPacketRecordProgram_run] at hvalid
  change IsValidOriginalMarginalPhysicalRecordAt P L
    operation scalar fallback
      (table, (source.val.2, cache)) at hvalid
  obtain ⟨hsource, hcache, hclosed, hroot⟩ := hvalid
  obtain ⟨_, _, hpreservesSupport, hlen, hrows,
    hframe⟩ := hsource
  have hpositive' : 0 <
      originalMarginalPrefixArity P L table.val.val.1 := by
    rw [htableBase]
    exact hpositive
  have hfamily :=
    originalMarginalHigherClassSweepProgram_at_isPhysicalFamily_of_paperBO
      P L hBO scalar fallback operation hmalTsev
        classReset table hpositive' hpreservesSupport
        source.val.2.1 hlen source.val.2.2 hrows hframe
        cache hcache hclosed hroot hpreservesClass
  rw [sourceBuiltCompletedPacketRecordProgram_at_of_paperBO_run]
  exact completedHigherPacketRecordProgram_hasExactRows
    P L scalar fallback operation hmalTsev classReset
      table source.val.2.1 source.val.2.2 cache input index
      (htableBase.trans hbase) hfamily


end SymPlGH.Problem.CaiChen
