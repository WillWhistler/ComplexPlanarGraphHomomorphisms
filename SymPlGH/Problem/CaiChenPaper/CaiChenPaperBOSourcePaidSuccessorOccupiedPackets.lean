module

public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourcePaidSuccessorClassFamily
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidSuccessorPacketRecordSemantic
public import SymPlGH.Problem.CaiChen.CaiChenTaggedClassPacketErasure
public import SymPlGH.Problem.CaiChen.CaiChenPacketRecordDescendingProgram

/-!
# Occupied source-paid successor class packets under paper BO

The tagged sweep is filtered to nonempty class frames, then its tags
are erased. Every surviving class state still has a sound physical
representative and the retained rows have a fixed-domain bound.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured


/-- Under block orthogonality, properties of the occupied successor packets. -/
theorem sourcePaidSuccessorOccupiedPackets_properties_of_paperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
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
    (hcount :
      (sourcePaidSuccessorPrefixArity P L fallback operation
        table.val.1 + 1) + table.val.1.val.2.length =
          table.val.1.val.1.val.variableCount)
    (hpositive : 0 < sourcePaidSuccessorPrefixArity P L
      fallback operation table.val.1)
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
    let packet := sourcePaidSuccessorHigherPacket P L
      fallback operation default capConstant capExponent
      table hcount hrow
    let tagged := (sourcePaidSuccessorClassSweepProgram P L
      fallback operation default capConstant capExponent
      hexactRow reset).run
        (table, ((markers, rows), cache))
    let packets := (taggedNonemptyPacketsProgram P).run tagged
    let classOf := classOfNonemptyFrameState P
      (originalSplitMarginal P L
        (table.val.1.val.1, table.val.1.val.2.length)
        hcount) packet fallback
    (∀ entry ∈ packets,
      entry.1 = List.ofFn (packet.vector
        (classOf entry.2)) ∧
      entry.2.1.length = sourcePaidSuccessorPrefixArity
        P L fallback operation table.val.1 ∧
      (∀ row ∈ entry.2.2,
        row.length = sourcePaidSuccessorPrefixArity P L
          fallback operation table.val.1) ∧
      PreservesRelation operation
        (fun pre => packet.label pre =
          some (classOf entry.2)) ∧
      MalTsevFrame
        (fun pre => packet.label pre =
          some (classOf entry.2))
        (fun pre => List.ofFn pre ∈ entry.2.2)) ∧
    (∀ (pre : Fin (sourcePaidSuccessorPrefixArity P L
        fallback operation table.val.1) → Fin d)
        (classId : Fin d),
      packet.label pre = some classId →
        ∃ entry ∈ packets, classOf entry.2 = classId) ∧
    (packets.flatMap (fun entry => entry.2.2)).length ≤
      d * (sourcePaidSuccessorPrefixArity P L fallback
        operation table.val.1 * d +
        sourcePaidSuccessorPrefixArity P L fallback operation
          table.val.1 * d * d) := by
  dsimp only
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
  have hfamily := sourcePaidSuccessorClassSweep_isPhysicalFamily_of_paperBO
    P L hBO fallback operation hmalTsev
    hcommon default capConstant capExponent hexactRow
    reset table hcount hpositive markers hlen rows hrows
    hframe cache hcache hclosed hroot
  have hentry : ∀ entry ∈ tagged,
      entry.2.1 = List.ofFn (packet.vector entry.1) ∧
      entry.2.2.1.length =
        sourcePaidSuccessorPrefixArity P L fallback
          operation table.val.1 ∧
      (∀ row ∈ entry.2.2.2,
        row.length = sourcePaidSuccessorPrefixArity P L
          fallback operation table.val.1) ∧
      (∀ row ∈ entry.2.2.2,
        ∃ witness : Fin (sourcePaidSuccessorPrefixArity P L
          fallback operation table.val.1) → Fin d,
          List.ofFn witness = row ∧
            packet.label witness = some entry.1) ∧
      PreservesRelation operation
        (fun pre => packet.label pre = some entry.1) ∧
      MalTsevFrame
        (fun pre => packet.label pre = some entry.1)
        (fun pre => List.ofFn pre ∈ entry.2.2.2) := by
    intro entry hmem
    obtain ⟨hvector, hmarkers, hrowLengths,
      hpreserves, hclassFrame⟩ := hfamily.1 entry hmem
    refine ⟨hvector, hmarkers, hrowLengths, ?_,
      hpreserves, hclassFrame⟩
    change entry ∈
      (sourcePaidSuccessorClassSweepProgram P L fallback
        operation default capConstant capExponent hexactRow
        reset).run (table, ((markers, rows), cache)) at hmem
    rw [sourcePaidSuccessorClassSweepProgram_run] at hmem
    obtain ⟨classId, _, hentryEq⟩ := List.mem_map.mp hmem
    subst entry
    obtain ⟨hsound, _, _, _⟩ :=
      sourcePaidSuccessorClassFrameProgram_properties_of_paperBO
        P L hBO fallback operation
        hmalTsev hcommon default capConstant capExponent
        hexactRow reset table hcount hpositive markers
        hlen rows hrows hframe cache hcache hclosed hroot
        classId
    rw [sourcePaidSuccessorClassEntryProgram_run]
    intro row hrowMem
    obtain ⟨witness, hwitness, hfiber⟩ :=
      hsound row hrowMem
    exact ⟨witness, hwitness,
      (sourcePaidSuccessorHigherPacket_label_iff P L
        fallback operation default capConstant capExponent
        table hcount hrow witness classId).2 hfiber⟩
  have htagged := taggedNonemptyPackets_properties
    P (originalSplitMarginal P L
      (table.val.1.val.1, table.val.1.val.2.length)
      hcount) packet fallback operation tagged hentry
        hfamily.2.1
  let bound := sourcePaidSuccessorPrefixArity P L fallback
    operation table.val.1 * d +
      sourcePaidSuccessorPrefixArity P L fallback operation
        table.val.1 * d * d
  have htaggedRows : ∀ entry ∈ tagged,
      entry.2.2.2.length ≤ bound := by
    intro entry hmem
    change entry ∈
      (sourcePaidSuccessorClassSweepProgram P L fallback
        operation default capConstant capExponent hexactRow
        reset).run (table, ((markers, rows), cache)) at hmem
    rw [sourcePaidSuccessorClassSweepProgram_run] at hmem
    obtain ⟨classId, _, hentryEq⟩ := List.mem_map.mp hmem
    subst entry
    obtain ⟨_, _, hbound, _⟩ :=
      sourcePaidSuccessorClassFrameProgram_properties_of_paperBO
        P L hBO fallback operation
        hmalTsev hcommon default capConstant capExponent
        hexactRow reset table hcount hpositive markers
        hlen rows hrows hframe cache hcache hclosed hroot
        classId
    rw [sourcePaidSuccessorClassEntryProgram_run]
    exact hbound
  have hsize : tagged.length = d :=
    sourcePaidSuccessorClassSweepProgram_length P L
      fallback operation default capConstant capExponent
        hexactRow reset (table, ((markers, rows), cache))
  have hrowsBound := taggedNonemptyPackets_rowCount_le
    P tagged bound htaggedRows
  have hrowsBound' :
      (((tagged.filter fun entry =>
          !entry.2.2.2.isEmpty).map Prod.snd).flatMap
            (fun entry => entry.2.2)).length ≤
        d * bound := by
    exact hrowsBound.trans_eq
      (congrArg (fun count => count * bound) hsize)
  simpa only [taggedNonemptyPacketsProgram_run] using
    ⟨htagged.1, htagged.2, hrowsBound'⟩

end SymPlGH.Problem.CaiChen
