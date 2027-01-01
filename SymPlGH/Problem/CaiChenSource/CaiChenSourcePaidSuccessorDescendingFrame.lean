module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidSuccessorOccupiedPackets
public import SymPlGH.Problem.CaiChenSource.CaiChenSourceBuiltHigherDescending

/-!
# Descending frame from source-paid successor packets

The occupied physical classes pass through the survivor,
union, and last-coordinate projection programs. Their output frames
the next suffix marginal after exact cancellation.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured


/-- The successor packet record is a descending frame. -/
theorem sourcePaidSuccessorPacketRecord_descendingFrame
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
    (rowArity : ℕ)
    (hhigh : ((rowArity + 1) + 1) +
      table.val.1.val.2.length =
        table.val.1.val.1.val.variableCount)
    (hlow : (rowArity + 1) +
      (table.val.1.val.2.length + 1) =
        table.val.1.val.1.val.variableCount)
    (hcount :
      (sourcePaidSuccessorPrefixArity P L fallback operation
        table.val.1 + 1) + table.val.1.val.2.length =
          table.val.1.val.1.val.variableCount)
    (hpreservesLower : PreservesRelation operation
      (fun pre : Fin (rowArity + 1) → Fin d =>
        sumLastRow P
          (table.val.1.val.1.val.nonplanarMarginal L
            table.val.1.val.1.property
            ((rowArity + 1) + 1)
            table.val.1.val.2.length hhigh) pre ≠ 0))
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
            capConstant capExponent) default table) 0) :
    let input := table.val.1.val.1
    let suffix := table.val.1.val.2.length
    let record := (sourcePaidSuccessorPacketRecordProgram P L
      fallback operation default capConstant capExponent
      hexactRow reset).run
        (table, ((markers, rows), cache))
    (∀ row ∈ (packetRecordDescendingFrameProgram P L fallback
        operation).run record, row.length = rowArity) ∧
    MalTsevFrame
      (fun pre : Fin rowArity → Fin d =>
        nonplanarRowVector
          (input.val.nonplanarMarginal L input.property
            (rowArity + 1) (suffix + 1) hlow) pre ≠ 0)
      (fun pre => List.ofFn pre ∈
        (packetRecordDescendingFrameProgram P L fallback
          operation).run record) := by
  dsimp only
  have hpositive : 0 <
      sourcePaidSuccessorPrefixArity P L fallback operation
        table.val.1 := by
    simp only [sourcePaidSuccessorPrefixArity,
      originalMarginalPrefixArity]
    omega
  obtain ⟨hpackets, hcover, _⟩ :=
    sourcePaidSuccessorOccupiedPackets_properties
      P L hfinite certificate fallback operation
      hmalTsev hcommon default capConstant capExponent
      hexactRow reset table hcount hpositive markers
      hlen rows hrows hframe cache hcache hclosed hroot
  let hrow : ∀ pre,
      SourcePaidSuccessorRowSupported P L fallback operation
        table.val.1 pre →
      (sourcePaidSuccessorRowProgram P L fallback operation
        capConstant capExponent).run
          (table.val.1, List.ofFn pre) =
        List.ofFn (sourcePaidSuccessorRowValue P L fallback
          operation table.val.1 pre) :=
    fun pre hpre =>
      sourcePaidSuccessorRowProgram_exact_on_support P L
        fallback operation capConstant capExponent
        hexactRow table.val.1 pre hpre
  let packet := sourcePaidSuccessorHigherPacket P L fallback
    operation default capConstant capExponent table hcount
      hrow
  let tagged := (sourcePaidSuccessorClassSweepProgram P L
    fallback operation default capConstant capExponent
    hexactRow reset).run (table, ((markers, rows), cache))
  let packets := (taggedNonemptyPacketsProgram P).run tagged
  let classOf := classOfNonemptyFrameState P
    (originalSplitMarginal P L
      (table.val.1.val.1, table.val.1.val.2.length)
      hcount) packet fallback
  have hprefix : sourcePaidSuccessorPrefixArity P L
      fallback operation table.val.1 = rowArity + 1 := by
    change originalMarginalPrefixArity P L
      (table.val.1.val.1, table.val.1.val.2.length) =
        rowArity + 1
    exact originalMarginalPrefixArity_eq_highSplit P L
      table.val.1.val.1 rowArity
      table.val.1.val.2.length hhigh
  have hmarkers : markers.length = rowArity + 1 :=
    hlen.trans hprefix
  let selected := (survivingClassStatesProgram P).run packets
  let relation : SplitLocalClassState d →
      (Fin (sourcePaidSuccessorPrefixArity P L fallback
        operation table.val.1) → Fin d) → Prop :=
    fun state pre => packet.label pre = some (classOf state)
  have hselected : ∀ state ∈ selected,
      state.1.length = sourcePaidSuccessorPrefixArity P L
        fallback operation table.val.1 ∧
      (∀ candidate ∈ state.2,
        candidate.length = sourcePaidSuccessorPrefixArity P L
          fallback operation table.val.1) ∧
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
  have hshape' : ∀ row ∈
      (malTsevDropLastFrameProgram d).run
        ((unionExpandedFrameProgram d fallback operation).run
          (markers, selected)),
      row.length = rowArity := by
    intro row hmem
    have hlength := hshape row hmem
    rw [hprefix] at hlength
    omega
  have hfunction : HEq
      (originalSplitMarginal P L
        (table.val.1.val.1, table.val.1.val.2.length)
        hcount)
      (table.val.1.val.1.val.nonplanarMarginal L
        table.val.1.val.1.property
        ((rowArity + 1) + 1)
        table.val.1.val.2.length hhigh) :=
    originalSplitMarginal_eq_highSplit P L
      table.val.1.val.1 rowArity
      table.val.1.val.2.length hhigh hcount
  let transported := packet.ofHEq P hprefix hfunction
  obtain ⟨hpackets', hcover'⟩ :=
    higherPacketFacts_ofHEq P hprefix hfunction
      packet operation classOf packets hpackets hcover
  have hdescent :=
    descendingOriginalMarginalRowFrame_of_higherPackets
      P L table.val.1.val.1 rowArity
      table.val.1.val.2.length hhigh hlow transported
      fallback operation hmalTsev hpreservesLower classOf
      packets hpackets' hcover' markers hmarkers
  change (∀ row ∈
      (packetRecordDescendingFrameProgram P L fallback
        operation).run
          ((sourcePaidSuccessorPacketRecordProgram P L
            fallback operation default capConstant capExponent
            hexactRow reset).run
              (table, ((markers, rows), cache))),
      row.length = rowArity) ∧
    MalTsevFrame _ (fun pre => List.ofFn pre ∈
    (packetRecordDescendingFrameProgram P L fallback
      operation).run
        ((sourcePaidSuccessorPacketRecordProgram P L fallback
          operation default capConstant capExponent
          hexactRow reset).run
            (table, ((markers, rows), cache))))
  rw [sourcePaidSuccessorPacketRecordProgram_run,
    packetRecordDescendingFrameProgram_run]
  exact ⟨hshape', hdescent⟩

end SymPlGH.Problem.CaiChen
