module

public import SymPlGH.Problem.CaiChen.CaiChenPacketRecordDescendingProgram

/-!
# Lower-support frame certified from a stored physical packet record

The completed record is read through occupied-class filtering, exact
representative-sum selection, union expansion, and final-coordinate
projection. The lower-support preservation premise is explicit.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The source-built completed packet record prints a Mal'tsev frame
for the next lower original marginal support. -/
theorem completedHigherPacketRecordProgram_descendingFrame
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
          source.val classId)) :
    MalTsevFrame
      (fun pre : Fin rowArity → Fin d =>
        nonplanarRowVector
          (input.val.nonplanarMarginal L input.property
            (rowArity + 1) (suffix + 1) hlow)
          pre ≠ 0)
      (fun pre => List.ofFn pre ∈
        (packetRecordDescendingFrameProgram P L fallback
          operation).run
            ((completedHigherPacketRecordProgram P L scalar
              fallback operation reset).run
                (source, ((markers, rows), cache)))) := by
  have hdesc :=
    originalMarginalHigherNonemptyPackets_at_descendingFrame
      P L certificate scalar fallback operation hmalTsev
      reset source input rowArity suffix hbase hhigh hlow
      hpreservesLower hpreservesSupport markers hlen rows
      hrows hframe cache hcache hclosed hroot
      hpreservesClass
  dsimp only at hdesc
  simpa only [completedHigherPacketRecordProgram_descendingFrame_eq_at]
    using hdesc

/-- The lower frame printed from a completed record has a direct
source-arity row cap when the stored record satisfies the checked
physical and class-sweep resources. -/
theorem completedHigherPacketRecordProgram_descendingFrame_rows_le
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
    (retained : SplitLocalClassRetained P L scalar)
    (hpositive : 0 < originalMarginalPrefixArity P L
      retained.1.val.val.1)
    (hvalid : IsValidOriginalMarginalPhysicalRecordAt
      P L operation scalar fallback
        (retained.1.val, retained.2))
    (hpreservesClass : ∀ classId : Fin d,
      PreservesRelation operation
        (OriginalMarginalRayClassFiber P L scalar
          fallback retained.1.val classId)) :
    ((packetRecordDescendingFrameProgram P L fallback
      operation).run
        ((completedHigherPacketRecordProgram P L scalar
          fallback operation reset).run retained)).length ≤
      expandedAmbientFrameRowBudget d
        (originalMarginalPrefixArity P L
          retained.1.val.val.1) := by
  let record := (completedHigherPacketRecordProgram P L scalar
    fallback operation reset).run retained
  let n := originalMarginalPrefixArity P L
    retained.1.val.val.1
  have hvalidCopy := hvalid
  obtain ⟨hsource, _, _, _⟩ := hvalid
  obtain ⟨_, _, _, hlen, _, _⟩ := hsource
  have hmarkers : record.1.2.1.1.length = n := by
    dsimp only [record, n]
    rw [completedHigherPacketRecordProgram_run]
    exact hlen
  have hentries : record.2.length ≤ d := by
    have hcount :=
      completedHigherPacketRecordProgram_priorStates_length
        P L scalar fallback operation reset retained
    simpa only [List.length_map] using le_of_eq hcount
  have hstates :=
    completedHigherPacketRecordProgram_priorStates_rows
      P L certificate scalar fallback operation hmalTsev
      reset retained hpositive hvalidCopy hpreservesClass
  have hentryRows : ∀ entry ∈ record.2,
      entry.2.2.2.length ≤ n * d + n * d * d := by
    intro entry hentry
    exact hstates entry.2.2
      (List.mem_map.mpr ⟨entry, hentry, rfl⟩)
  exact packetRecordDescendingFrameProgram_length_le_priorShape
    P L fallback operation record n hmarkers hentries
      hentryRows

/-- The projected frame's row count is bounded by a polynomial in
the encoded original CSP, independently of the number of descent
steps already taken. -/
theorem completedHigherPacketRecordProgram_descendingFrame_rows_le_source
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
    (retained : SplitLocalClassRetained P L scalar)
    (hpositive : 0 < originalMarginalPrefixArity P L
      retained.1.val.val.1)
    (hvalid : IsValidOriginalMarginalPhysicalRecordAt
      P L operation scalar fallback
        (retained.1.val, retained.2))
    (hpreservesClass : ∀ classId : Fin d,
      PreservesRelation operation
        (OriginalMarginalRayClassFiber P L scalar
          fallback retained.1.val classId)) :
    ((packetRecordDescendingFrameProgram P L fallback
      operation).run
        ((completedHigherPacketRecordProgram P L scalar
          fallback operation reset).run retained)).length ≤
      expandedAmbientFrameRowBudget d
        ((checkedRawCSPBitEncoding L).size
          retained.1.val.val.1.1) := by
  have hrows :=
    completedHigherPacketRecordProgram_descendingFrame_rows_le
      P L certificate scalar fallback operation hmalTsev
        reset retained hpositive hvalid hpreservesClass
  have hvars :=
    retained.1.val.val.1.1.val.variableCount_le_complexityBitEncoding_size
  have hn : originalMarginalPrefixArity P L
      retained.1.val.val.1 ≤
        (checkedRawCSPBitEncoding L).size
          retained.1.val.val.1.1 := by
    have hprefix : originalMarginalPrefixArity P L
        retained.1.val.val.1 ≤
          retained.1.val.val.1.1.val.variableCount := by
      unfold originalMarginalPrefixArity
      exact Nat.sub_le _ _
    exact hprefix.trans hvars
  have hmono : expandedAmbientFrameRowBudget d
      (originalMarginalPrefixArity P L
        retained.1.val.val.1) ≤
      expandedAmbientFrameRowBudget d
        ((checkedRawCSPBitEncoding L).size
          retained.1.val.val.1.1) := by
    unfold expandedAmbientFrameRowBudget
    dsimp only
    gcongr
  exact hrows.trans hmono

end SymPlGH.Problem.CaiChen
