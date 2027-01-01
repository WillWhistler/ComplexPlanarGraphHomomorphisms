module

public import SymPlGH.Problem.CaiChenSplit.CaiChenSplitLocalClassSweepSemantic
public import SymPlGH.Problem.CaiChen.CaiChenHigherPacketOccupiedVector

/-!
# Physical higher-class family from the checked tagged sweep

The sweep at a completed split prints every numeric class entry.
Its class frames, physical representative rows, coverage, and
occupied-vector nonzeroness discharge the selector's input contract.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The completed split's costed class sweep supplies a physical
family for membership scanning and row normalization. -/
theorem originalMarginalHigherClassSweepProgram_at_isPhysicalFamily
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (certificate : FiniteTypeStructuralCertificate P L)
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
    originalMarginalHigherClassSweepProgram_at_properties
      P L certificate scalar fallback operation hmalTsev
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

end SymPlGH.Problem.CaiChen
