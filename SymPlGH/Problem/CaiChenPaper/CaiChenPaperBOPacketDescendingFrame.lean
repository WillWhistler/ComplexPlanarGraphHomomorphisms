module

public import SymPlGH.Problem.CaiChen.CaiChenPacketRecordDescendingFrame
public import SymPlGH.Problem.CaiChen.CaiChenPacketRecordDescendingRowShape
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOFixedSplitDescending
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOPacketPriorShape
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOFixedSplitPacketSemantics

/-!
# Lower support frame from a stored paper-BO packet

The physical packet reader filters occupied classes, removes
cancelled representatives, expands the surviving frames and drops
the last coordinate. Paper BO supplies the class-frame semantics.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Under block orthogonality, the completed packet record is a descending frame. -/
theorem completedHigherPacketRecordProgram_descendingFrame_of_paperBO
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
    originalMarginalHigherNonemptyPackets_at_descendingFrame_of_paperBO
      P L hBO scalar fallback operation hmalTsev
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
theorem completedHigherPacketRecordProgram_descendingFrame_rows_le_of_paperBO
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
    completedHigherPacketRecordProgram_priorStates_rows_of_paperBO
      P L hBO scalar fallback operation hmalTsev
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
theorem completedHigherPacketRecordProgram_descendingFrame_rows_le_source_of_paperBO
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
    completedHigherPacketRecordProgram_descendingFrame_rows_le_of_paperBO
      P L hBO scalar fallback operation hmalTsev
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


/-- Under block orthogonality, every row of the descending frame of the completed packet record has
    length one less than the prefix arity. -/
theorem completedHigherPacketRecordProgram_descendingFrame_row_length_of_paperBO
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
    (hpositive : 0 < originalMarginalPrefixArity P L
      retained.1.val.val.1)
    (hvalid : IsValidOriginalMarginalPhysicalRecordAt
      P L operation scalar fallback
        (retained.1.val, retained.2))
    (hpreservesClass : ∀ classId : Fin d,
      PreservesRelation operation
        (OriginalMarginalRayClassFiber P L scalar
          fallback retained.1.val classId)) :
    ∀ row ∈
      (packetRecordDescendingFrameProgram P L fallback
        operation).run
          ((completedHigherPacketRecordProgram P L scalar
            fallback operation reset).run retained),
      row.length = originalMarginalPrefixArity P L
        retained.1.val.val.1 - 1 := by
  obtain ⟨hsource, hcache, hclosed, hroot⟩ := hvalid
  obtain ⟨_, _, hpreservesSupport, hlen,
    hrows, hframe⟩ := hsource
  let source := retained.1
  let markers := retained.2.1.1
  let rows := retained.2.1.2
  let cache := retained.2.2
  let packets :=
    (originalMarginalHigherNonemptyPacketsProgramAt
      P L scalar fallback operation reset).run retained
  let packet := originalMarginalHigherPacketAt
    P L scalar fallback source.val
      source.property.1 source.property.2
  let classOf := classOfNonemptyFrameState P
    (originalSplitMarginal P L source.val.val.1
      source.property.1) packet fallback
  obtain ⟨hpackets, _, _⟩ :=
    originalMarginalHigherNonemptyPackets_at_properties_of_paperBO
      P L hBO scalar fallback operation
      hmalTsev reset source hpositive hpreservesSupport
      markers hlen rows hrows hframe cache hcache
      hclosed hroot hpreservesClass
  let selected := (survivingClassStatesProgram P).run packets
  let relation : SplitLocalClassState d →
      (Fin (originalMarginalPrefixArity P L
        source.val.val.1) → Fin d) → Prop :=
    fun state pre => packet.label pre = some (classOf state)
  have hselected : ∀ state ∈ selected,
      state.1.length =
        originalMarginalPrefixArity P L source.val.val.1 ∧
      (∀ candidate ∈ state.2,
        candidate.length =
          originalMarginalPrefixArity P L source.val.val.1) ∧
      PreservesRelation operation (relation state) ∧
      MalTsevFrame (relation state)
        (fun tuple => List.ofFn tuple ∈ state.2) := by
    intro state hstate
    obtain ⟨entry, hentry, heq, _⟩ :=
      (mem_survivingClassStatesProgram_iff
        P packets state).mp hstate
    subst state
    have h := hpackets entry hentry
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.1,
      h.2.2.2.2⟩
  have hshape := descendingClassStates_dropLast_rows_length
    fallback operation hmalTsev relation selected
      hselected markers hlen
  intro row hrow
  rw [completedHigherPacketRecordProgram_descendingFrame_eq_at]
    at hrow
  exact hshape row hrow


end SymPlGH.Problem.CaiChen
