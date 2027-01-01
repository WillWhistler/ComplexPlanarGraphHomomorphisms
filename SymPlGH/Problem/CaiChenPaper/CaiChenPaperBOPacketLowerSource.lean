module

public import SymPlGH.Problem.CaiChen.CaiChenPacketRecordLowerPhysicalSource
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOPacketDescendingFrame

/-!
# Next physical source from a paper-BO packet

The stored completed record produces a typed support frame for the
next split, given an exact lower scalar and the stated preservation
facts.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Under block orthogonality, the lower physical source of the packet record is valid. -/
theorem completedHigherPacketRecordProgram_lowerPhysicalSource_valid_of_paperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (lowerScalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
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
    (input : CheckedRawCSP L)
    (rowArity suffix : ℕ)
    (hbase : source.val.val.1 = (input, suffix))
    (hhigh : ((rowArity + 1) + 1) + suffix =
      input.val.variableCount)
    (hlow : (rowArity + 1) + (suffix + 1) =
      input.val.variableCount)
    (hpreservesLower : PreservesRelation operation
      (fun pre : Fin (rowArity + 1) → Fin d =>
        sumLastRow P
          (input.val.nonplanarMarginal L input.property
            ((rowArity + 1) + 1) suffix hhigh)
          pre ≠ 0))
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
          source.val classId))    (hscalarLower : IsExactOriginalMarginalScalarAt
      P L lowerScalar (input, suffix + 1))
    (hpreservesLowerSupport : PreservesRelation operation
      (OriginalMarginalRowSupported P L
        (input, suffix + 1))) :
    let printed := (packetRecordDescendingFrameProgram
      P L fallback operation).run
        ((completedHigherPacketRecordProgram P L scalar
          fallback operation reset).run
            (source, ((markers, rows), cache)))
    IsValidPhysicalRayTableSource P L operation lowerScalar
      ((input, suffix + 1), (markers.dropLast, printed)) := by
  dsimp only
  let retained : SplitLocalClassRetained P L scalar :=
    (source, ((markers, rows), cache))
  let printed := (packetRecordDescendingFrameProgram
    P L fallback operation).run
      ((completedHigherPacketRecordProgram P L scalar
        fallback operation reset).run retained)
  have hprefix : originalMarginalPrefixArity P L
      source.val.val.1 = rowArity + 1 := by
    rw [hbase]
    exact originalMarginalPrefixArity_eq_highSplit
      P L input rowArity suffix hhigh
  have hpositive : 0 < originalMarginalPrefixArity
      P L source.val.val.1 := by omega
  have hsourceValid : IsValidPhysicalRayTableSource
      P L operation scalar
        (source.val.val.1, ((markers, rows))) :=
    ⟨source.property.1, source.property.2,
      hpreservesSupport, hlen, hrows, hframe⟩
  have hvalid : IsValidOriginalMarginalPhysicalRecordAt
      P L operation scalar fallback
        (source.val, ((markers, rows), cache)) :=
    ⟨hsourceValid, hcache, hclosed, hroot⟩
  have hprintedRows : ∀ row ∈ printed,
      row.length = rowArity := by
    intro row hrow
    have h :=
      completedHigherPacketRecordProgram_descendingFrame_row_length_of_paperBO
        P L hBO scalar fallback operation hmalTsev
        reset retained hpositive hvalid hpreservesClass
        row hrow
    simpa only [retained, hprefix, Nat.add_sub_cancel_right]
      using h
  have hprintedFrame :=
    completedHigherPacketRecordProgram_descendingFrame_of_paperBO
      P L hBO scalar fallback operation hmalTsev
      reset source input rowArity suffix hbase hhigh hlow
      hpreservesLower hpreservesSupport markers hlen rows
      hrows hframe cache hcache hclosed hroot
      hpreservesClass
  have hmarkers : markers.length = rowArity + 1 :=
    hlen.trans hprefix
  exact lowerPhysicalRaySource_valid_of_descendingFrame
    P L operation lowerScalar input rowArity suffix hlow
      markers hmarkers printed hprintedRows hprintedFrame
      hscalarLower hpreservesLowerSupport


end SymPlGH.Problem.CaiChen
