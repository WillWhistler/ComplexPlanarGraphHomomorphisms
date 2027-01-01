module

public import SymPlGH.Problem.CaiChen.CaiChenCompletedPacketRecordBitCap
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOFixedSplitPacketSemantics
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSplitLocalLabel

/-!
# Original-source bit bound for a completed paper-BO packet

The physical ray table, support frame, cache, and tagged class
entries satisfy the same direct encoding envelope as the ordinary
packet when their printed resources are certified under paper BO.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Under block orthogonality, the packet record is bounded by the source. -/
theorem completedHigherPacketRecordProgram_size_le_source_of_paperBO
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
    (retained : SplitLocalClassRetained P L scalar)
    (hpositive : 0 <
      originalMarginalPrefixArity P L
        retained.1.val.val.1)
    (hvalid : IsValidOriginalMarginalPhysicalRecordAt
      P L operation scalar fallback
        (retained.1.val, retained.2))
    (hpreservesClass : ∀ classId : Fin d,
      PreservesRelation operation
        (OriginalMarginalRayClassFiber P L scalar
          fallback retained.1.val classId))
    (ambientRowsBound : ℕ)
    (hambientCount : retained.2.1.2.length ≤
      ambientRowsBound)
    (tableBits : ℕ)
    (htable :
      (listBitEncoding
        (listBitEncoding P.bitEncoding)).size
          retained.1.val.val.2 ≤ tableBits) :
    (originalMarginalPacketRecordEncoding P L).size
      ((completedHigherPacketRecordProgram P L scalar
        fallback operation reset).run retained) ≤
    completedPhysicalPacketRecordBitBudget P L
      ((checkedRawCSPBitEncoding L).size
        retained.1.val.val.1.1) tableBits
          ambientRowsBound := by
  obtain ⟨hsource, hcache, hclosed, hroot⟩ :=
    hvalid
  obtain ⟨hcount, hscalar, hpreservesSupport,
    hmarkers, hrows, hframe⟩ := hsource
  have hpartition :=
    originalMarginalSuppliedRayLabel_typePartition_at_of_paperBO
      P L hBO scalar fallback retained.1.val
      retained.1.property.1 retained.1.property.2
  have hprops :=
    originalMarginalHigherClassSweepProgram_at_properties_of_paperBO
      P L hBO scalar fallback operation
      hmalTsev reset retained.1 hpositive
      hpreservesSupport retained.2.1.1 hmarkers
      retained.2.1.2 hrows hframe retained.2.2
      hcache hclosed hroot hpreservesClass
  let entries :=
    (originalMarginalHigherClassSweepProgramAt P L
      scalar fallback operation reset).run retained
  have hshape : ∀ entry ∈ entries,
      entry.2.1 = List.ofFn
        (physicalRayVector P retained.1.val.val.2
          entry.1) ∧
      entry.2.2.1.length =
        originalMarginalPrefixArity P L
          retained.1.val.val.1 ∧
      (∀ row ∈ entry.2.2.2,
        row.length =
          originalMarginalPrefixArity P L
            retained.1.val.val.1) ∧
      entry.2.2.2.length ≤
        originalMarginalPrefixArity P L
          retained.1.val.val.1 * d +
        originalMarginalPrefixArity P L
          retained.1.val.val.1 * d * d := by
    intro entry hmem
    obtain ⟨hvector, hmarkers', hrows', _, _, _,
      hbound⟩ := hprops.1 entry hmem
    exact ⟨hvector, hmarkers', hrows', hbound⟩
  rw [completedHigherPacketRecordProgram_run]
  exact originalMarginalPacketRecord_size_le_source
    P L ((retained.1.val, retained.2), entries)
      hcount tableBits htable hmarkers ambientRowsBound
      hambientCount
      hrows
      (OriginalMarginalRowSupported P L
        retained.1.val.val.1)
      (suppliedRayClassLabel P
        (prodBitEncoding
          (checkedRawCSPBitEncoding L) natBitEncoding)
        (originalMarginalCoordinateRowProgram P L scalar)
        fallback retained.1.val)
      hpartition hcache
      (originalMarginalHigherClassSweepProgram_at_length
        P L scalar fallback operation reset retained)
      hshape


end SymPlGH.Problem.CaiChen
