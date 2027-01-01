module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidSuccessorRecordBounds
public import SymPlGH.Problem.CaiChen.CaiChenCertifiedSuccessorLowerFrame
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidBuiltLowerMarkers

/-!
# Certified next frame from a completed source-paid successor record

The new top record supplies the next ambient support frame. Its
base, markers, row width, frame coverage, and row budget are all
checked against the original CSP and runtime stack length.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured


/-- The successor packet record gives the next frame. -/
theorem sourcePaidSuccessorPacketRecord_nextFrame
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (certificate : FiniteTypeStructuralCertificate P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (hcommon : ∀ (n : ℕ)
      (relation : (Fin n → Fin d) → Prop),
      NonplanarPPRelation P L n relation →
        PreservesRelation operation relation)
    (default : Fin d)
    (defaultRecord : OriginalMarginalPacketRecord P L)
    (capConstant capExponent : ℕ)
    (hexactRow : ∀ (source : SourcePaidPacketStackSource P L
          fallback operation)
        (pre : List (Fin d)),
      (pre.length + 1) + source.val.2.length =
        source.val.1.val.variableCount →
      (sourcePaidSuccessorRowProgram P L fallback operation
        capConstant capExponent).run (source, pre) =
        List.ofFn (fun colour : Fin d =>
          suffixMarginal (rawListWeight L source.val.1)
            source.val.2.length (pre ++ [colour])))
    (reset : PhysicalTypeSearchFullState
      (NumericSwapSequenceContext
        (SourcePaidSuccessorCompleteRayTable P L fallback
          operation)) d)
    (table : SourcePaidSuccessorCompleteRayTable P L fallback
      operation)
    (markers : List Unit)
    (hlen : markers.length =
      sourcePaidSuccessorPrefixArity P L fallback operation
        table.val.1)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows,
      row.length = sourcePaidSuccessorPrefixArity P L
        fallback operation table.val.1)
    (hframe : MalTsevFrame
      (SourcePaidSuccessorRowSupported P L fallback operation
        table.val.1)
      (fun tuple => List.ofFn tuple ∈ rows))
    (cache : List (List (List (Fin d))))
    (hcache : IsFaithfulPhysicalTypeCache
      (SourcePaidSuccessorRowSupported P L fallback operation
        table.val.1)
      (suppliedRayClassLabel P
        (sourcePaidPacketStackSourceEncoding P L fallback
          operation)
        (sourcePaidSuccessorRowProgram P L fallback operation
          capConstant capExponent) default table) cache)
    (hclosed : IsSuccessorClosedTypeList
      (SourcePaidSuccessorRowSupported P L fallback operation
        table.val.1)
      (suppliedRayClassLabel P
        (sourcePaidPacketStackSourceEncoding P L fallback
          operation)
        (sourcePaidSuccessorRowProgram P L fallback operation
          capConstant capExponent) default table)
      (physicalKnownTypes cache))
    (hroot : physicalKnownTypes cache
      ⟨0, Nat.zero_lt_succ
        (sourcePaidSuccessorPrefixArity P L fallback
          operation table.val.1)⟩ =
      levelTypes
        (SourcePaidSuccessorRowSupported P L fallback operation
          table.val.1)
        (suppliedRayClassLabel P
          (sourcePaidPacketStackSourceEncoding P L fallback
            operation)
          (sourcePaidSuccessorRowProgram P L fallback operation
            capConstant capExponent) default table) 0)
    (hroomNew : (table.val.1.val.2 ++
      [(sourcePaidSuccessorPacketRecordProgram P L fallback
        operation default capConstant capExponent hexactRow
        reset).run (table, ((markers, rows), cache))]).length +
      2 ≤ table.val.1.val.1.val.variableCount)
    (hpaidNew : IsSourcePaidOriginalMarginalPacketStack P L
      fallback operation table.val.1.val.1
      (table.val.1.val.2 ++
        [(sourcePaidSuccessorPacketRecordProgram P L fallback
          operation default capConstant capExponent
          hexactRow reset).run
            (table, ((markers, rows), cache))])) :
    let record := (sourcePaidSuccessorPacketRecordProgram P L
      fallback operation default capConstant capExponent
      hexactRow reset).run
        (table, ((markers, rows), cache))
    let next : SourcePaidPacketStackSource P L fallback
        operation :=
      ⟨(table.val.1.val.1,
        table.val.1.val.2 ++ [record]), hpaidNew⟩
    IsCertifiedSourcePaidSuccessorLowerFrame P L fallback
      operation defaultRecord next := by
  dsimp only
  let input := table.val.1.val.1
  let suffix := table.val.1.val.2.length
  let record := (sourcePaidSuccessorPacketRecordProgram P L
    fallback operation default capConstant capExponent
    hexactRow reset).run (table, ((markers, rows), cache))
  let newStack := table.val.1.val.2 ++ [record]
  let next : SourcePaidPacketStackSource P L fallback
      operation := ⟨(input, newStack), hpaidNew⟩
  have hnextLength : newStack.length = suffix + 1 := by
    simp [newStack, suffix]
  let rowArity := sourcePaidSuccessorPrefixArity P L fallback
    operation next
  have hroom : suffix + 3 ≤ input.val.variableCount := by
    change newStack.length + 2 ≤ input.val.variableCount
      at hroomNew
    simp only [newStack, List.length_append,
      List.length_singleton] at hroomNew
    dsimp only [suffix]
    omega
  have hhigh : ((rowArity + 1) + 1) + suffix =
      input.val.variableCount := by
    dsimp only [rowArity, sourcePaidSuccessorPrefixArity,
      originalMarginalPrefixArity, next]
    rw [hnextLength]
    omega
  have hlow : (rowArity + 1) + (suffix + 1) =
      input.val.variableCount := by omega
  have hcount :
      (sourcePaidSuccessorPrefixArity P L fallback operation
        table.val.1 + 1) + suffix =
          input.val.variableCount := by
    change (originalMarginalPrefixArity P L
      (input, suffix) + 1) + suffix = input.val.variableCount
    rw [originalMarginalPrefixArity_eq_highSplit P L
      input rowArity suffix hhigh]
    exact hhigh
  have hprefix : sourcePaidSuccessorPrefixArity P L
      fallback operation table.val.1 = rowArity + 1 := by
    change originalMarginalPrefixArity P L
      (input, suffix) = rowArity + 1
    exact originalMarginalPrefixArity_eq_highSplit P L
      input rowArity suffix hhigh
  have hpositive : 0 < sourcePaidSuccessorPrefixArity P L
      fallback operation table.val.1 := by omega
  have hreal : NonplanarRealizable L (rowArity + 1)
      (input.val.nonplanarMarginal L input.property
        (rowArity + 1) (suffix + 1) hlow) :=
    input.val.nonplanarMarginal_realizable L input.property
      (rowArity + 1) (suffix + 1) hlow
  have hpreservesLower : PreservesRelation operation
      (fun pre : Fin (rowArity + 1) → Fin d =>
        sumLastRow P
          (input.val.nonplanarMarginal L input.property
            ((rowArity + 1) + 1) suffix hhigh) pre ≠ 0) := by
    have hpres := hcommon (rowArity + 1)
      (fun pre =>
        input.val.nonplanarMarginal L input.property
          (rowArity + 1) (suffix + 1) hlow pre ≠ 0)
      (NonplanarPPRelation.support hreal)
    convert hpres using 1
    funext pre
    apply propext
    rw [originalMarginal_sumLast_eq_next P L input
      rowArity suffix hhigh hlow pre]
  have hdesc := sourcePaidSuccessorPacketRecord_descendingFrame
    P L hfinite certificate fallback operation hmalTsev
    hcommon default capConstant capExponent hexactRow
    reset table rowArity hhigh hlow hcount hpreservesLower
    markers hlen rows hrows hframe cache hcache hclosed hroot
  have hbound :=
    sourcePaidSuccessorPacketRecord_descendingRows_le_source
      P L fallback operation default capConstant capExponent
      hexactRow reset table markers hlen rows cache
  have htop : (stackTopPacketRecordProgram P L
      defaultRecord).run newStack = record := by
    rw [stackTopPacketRecordProgram_run]
    simp [newStack]
  have hlower :
      (sourcePaidStackRawLowerFrameProgram P L fallback
        operation defaultRecord).run (input, newStack) =
        ((input, suffix + 1),
          (markers.dropLast,
            (packetRecordDescendingFrameProgram P L fallback
              operation).run record)) := by
    rw [sourcePaidStackRawLowerFrameProgram_run, htop,
      packetRecordLowerRawSourceProgram_run]
    dsimp only [record]
    rw [sourcePaidSuccessorPacketRecordProgram_run]
    rfl
  have hnextArity : sourcePaidSuccessorPrefixArity P L
      fallback operation next = rowArity := by
    rfl
  refine {
    nonempty := ?_
    room := ?_
    base := ?_
    markers := ?_
    rowsWidth := ?_
    frame := ?_
    rowsBound := ?_
  }
  · change 0 < newStack.length
    rw [hnextLength]
    omega
  · change newStack.length + 1 ≤ input.val.variableCount
    rw [hnextLength]
    omega
  · change ((sourcePaidStackRawLowerFrameProgram P L fallback
      operation defaultRecord).run (input, newStack)).1 =
        (input, newStack.length)
    rw [hlower, hnextLength]
  · change ((sourcePaidStackRawLowerFrameProgram P L fallback
      operation defaultRecord).run (input, newStack)).2.1.length =
        sourcePaidSuccessorPrefixArity P L fallback
          operation next
    rw [hlower, hnextArity, List.length_dropLast, hlen,
      hprefix]
    omega
  · intro row hrow
    change row ∈
      ((sourcePaidStackRawLowerFrameProgram P L fallback
        operation defaultRecord).run (input, newStack)).2.2
      at hrow
    rw [hlower] at hrow
    rw [hnextArity]
    exact hdesc.1 row hrow
  · rw [hlower]
    change MalTsevFrame
      (SourcePaidSuccessorRowSupported P L fallback
        operation next)
      (fun tuple => List.ofFn tuple ∈
        (packetRecordDescendingFrameProgram P L fallback
          operation).run record)
    have hnextCount :
        (originalMarginalPrefixArity P L
          (input, suffix + 1) + 1) + (suffix + 1) =
            input.val.variableCount := by
      simp only [originalMarginalPrefixArity]
      omega
    convert hdesc.2 using 1
    · funext pre
      apply propext
      have hnextCountRaw :
          (originalMarginalPrefixArity P L
            (input, newStack.length) + 1) +
            newStack.length = input.val.variableCount := by
        change (rowArity + 1) + newStack.length =
          input.val.variableCount
        rw [hnextLength]
        exact hlow
      change originalMarginalRowValue P L
        (input, newStack.length) pre ≠ 0 ↔ _
      simp only [originalMarginalRowValue,
        dite_eq_left hnextCountRaw]
      have hlowRaw : (rowArity + 1) + newStack.length =
          input.val.variableCount := by
        rw [hnextLength]
        exact hlow
      change nonplanarRowVector
          (input.val.nonplanarMarginal L input.property
            (rowArity + 1) newStack.length hlowRaw) pre ≠
          0 ↔ _
      have hsame :
          input.val.nonplanarMarginal L input.property
            (rowArity + 1) newStack.length hlowRaw =
          input.val.nonplanarMarginal L input.property
            (rowArity + 1) (suffix + 1) hlow := by
        generalize hs : newStack.length = s at hlowRaw ⊢
        have h : s = suffix + 1 := hs.symm.trans hnextLength
        cases h
        rfl
      rw [hsame]
  · change ((sourcePaidStackRawLowerFrameProgram P L fallback
      operation defaultRecord).run (input, newStack)).2.2.length ≤
        expandedAmbientFrameRowBudget d
          ((checkedRawCSPBitEncoding L).size input)
    rw [hlower]
    exact hbound

end SymPlGH.Problem.CaiChen
