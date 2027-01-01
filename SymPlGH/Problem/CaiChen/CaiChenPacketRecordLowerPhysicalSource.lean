module

public import SymPlGH.Problem.CaiChen.CaiChenPacketRecordDescendingRowShape

/-!
# The next physical source from a descending packet frame

The lower split uses its own exact scalar client. A sound frame and
correct physical row arities provide the cover needed by the next
ray-table construction.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Package a lower marginal support frame as the next physical
ray-table source. The lower exact scalar and support preservation are
separate resources. -/
theorem lowerPhysicalRaySource_valid_of_descendingFrame
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (lowerScalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (input : CheckedRawCSP L)
    (rowArity suffix : ℕ)
    (hlow : (rowArity + 1) + (suffix + 1) =
      input.val.variableCount)
    (markers : List Unit)
    (hmarkers : markers.length = rowArity + 1)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows, row.length = rowArity)
    (hframe : MalTsevFrame
      (fun pre : Fin rowArity → Fin d =>
        nonplanarRowVector
          (input.val.nonplanarMarginal L input.property
            (rowArity + 1) (suffix + 1) hlow)
          pre ≠ 0)
      (fun pre => List.ofFn pre ∈ rows))
    (hscalar : IsExactOriginalMarginalScalarAt
      P L lowerScalar (input, suffix + 1))
    (hpreserves : PreservesRelation operation
      (OriginalMarginalRowSupported P L
        (input, suffix + 1))) :
    IsValidPhysicalRayTableSource P L operation
      lowerScalar
      ((input, suffix + 1), (markers.dropLast, rows)) := by
  have hprefix : originalMarginalPrefixArity P L
      (input, suffix + 1) = rowArity := by
    simp only [originalMarginalPrefixArity]
    omega
  have hcount : (originalMarginalPrefixArity P L
      (input, suffix + 1) + 1) + (suffix + 1) =
        input.val.variableCount := by
    rw [hprefix]
    exact hlow
  have hmarkerLength : markers.dropLast.length =
      originalMarginalPrefixArity P L
        (input, suffix + 1) := by
    rw [List.length_dropLast, hmarkers, hprefix]
    omega
  have hrowLength : ∀ row ∈ rows,
      row.length = originalMarginalPrefixArity P L
        (input, suffix + 1) := by
    intro row hrow
    rw [hprefix]
    exact hrows row hrow
  have hlowerFrame : MalTsevFrame
      (OriginalMarginalRowSupported P L
        (input, suffix + 1))
      (fun pre => List.ofFn pre ∈ rows) := by
    cases hprefix
    convert hframe using 1
    funext pre
    apply propext
    simp only [OriginalMarginalRowSupported,
      originalMarginalRowValue, dite_eq_left hcount]
  exact ⟨hcount, hscalar, hpreserves,
    hmarkerLength, hrowLength, hlowerFrame⟩

/-- The completed physical packet record, read with the checked
occupancy and cancellation filters, supplies the next ray-table
source. The lower scalar client is explicit. -/
theorem completedHigherPacketRecordProgram_lowerPhysicalSource_valid
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (lowerScalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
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
      completedHigherPacketRecordProgram_descendingFrame_row_length
        P L certificate scalar fallback operation hmalTsev
        reset retained hpositive hvalid hpreservesClass
        row hrow
    simpa only [retained, hprefix, Nat.add_sub_cancel_right]
      using h
  have hprintedFrame :=
    completedHigherPacketRecordProgram_descendingFrame
      P L certificate scalar fallback operation hmalTsev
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
