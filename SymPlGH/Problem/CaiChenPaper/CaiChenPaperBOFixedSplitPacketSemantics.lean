module

public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOFixedSplitClassFrame
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSplitLocalCache
public import SymPlGH.Problem.CaiChenSplit.CaiChenSplitLocalFreshPackets
/-!
# Split-local occupied-packet semantics under paper BO

The same physical class sweeps and cache printer are certified using
paper Block Orthogonality's Type Partition after every selected
coordinate permutation.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Under block orthogonality the properties of the higher class entry. -/
theorem originalMarginalHigherClassEntryProgram_at_properties_of_paperBO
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
    (classId : Fin d)
    (hpreservesClass : PreservesRelation operation
      (OriginalMarginalRayClassFiber P L scalar fallback
        source.val classId)) :
    let packet := originalMarginalHigherPacketAt
      P L scalar fallback source.val
        source.property.1 source.property.2
    let entry :=
      (originalMarginalHigherClassEntryProgramAt
        P L scalar fallback operation reset).run
          ((source, ((markers, rows), cache)), classId)
    entry.1 = classId ∧
    entry.2.1 = List.ofFn (packet.vector classId) ∧
    entry.2.2.1.length =
      originalMarginalPrefixArity P L source.val.val.1 ∧
    (∀ row ∈ entry.2.2.2,
      ∃ witness : Fin
          (originalMarginalPrefixArity P L
            source.val.val.1) → Fin d,
        List.ofFn witness = row ∧
          packet.label witness = some classId) ∧
    PreservesRelation operation
      (fun pre => packet.label pre = some classId) ∧
    MalTsevFrame
      (fun pre => packet.label pre = some classId)
      (fun pre => List.ofFn pre ∈ entry.2.2.2) ∧
    entry.2.2.2.length ≤
      originalMarginalPrefixArity P L
        source.val.val.1 * d +
      originalMarginalPrefixArity P L
        source.val.val.1 * d * d := by
  let packet := originalMarginalHigherPacketAt P L scalar
    fallback source.val source.property.1 source.property.2
  let output :=
    (originalMarginalRayClassFullFrameProgramAt
      P L scalar fallback operation reset).run
        ((source, ((markers, rows), cache)), classId)
  obtain ⟨hsound, _, hbound, hclassFrame⟩ :=
    originalMarginalRayClassFullFrameProgram_at_properties_of_paperBO
      P L hBO scalar fallback operation hmalTsev
      reset source hpositive hpreservesSupport markers
      hlen rows hrows hframe cache hcache hclosed hroot
      classId hpreservesClass
  have hfiber :
      (fun pre => packet.label pre = some classId) =
        OriginalMarginalRayClassFiber P L scalar fallback
          source.val classId := by
    funext pre
    exact propext (by
      simpa only [packet, OriginalMarginalRayClassFiber,
        LabelledClassFiber] using
        originalMarginalHigherPacket_at_label_iff P L
          scalar fallback source.val source.property.1
          source.property.2 pre classId)
  have houtputSound : ∀ row ∈ output,
      ∃ witness : Fin
          (originalMarginalPrefixArity P L
            source.val.val.1) → Fin d,
        List.ofFn witness = row ∧
          packet.label witness = some classId := by
    intro row hrow
    obtain ⟨witness, hwitness, hfiberWitness⟩ :=
      hsound row hrow
    exact ⟨witness, hwitness, by
      change (fun pre => packet.label pre =
        some classId) witness
      rw [hfiber]
      exact hfiberWitness⟩
  change
    let entry :=
      (originalMarginalHigherClassEntryProgramAt
        P L scalar fallback operation reset).run
          ((source, ((markers, rows), cache)), classId)
    entry.1 = classId ∧
      entry.2.1 = List.ofFn (packet.vector classId) ∧
      entry.2.2.1.length =
        originalMarginalPrefixArity P L
          source.val.val.1 ∧
      (∀ row ∈ entry.2.2.2,
        ∃ witness, List.ofFn witness = row ∧
          packet.label witness = some classId) ∧
      PreservesRelation operation
        (fun pre => packet.label pre = some classId) ∧
      MalTsevFrame
        (fun pre => packet.label pre = some classId)
        (fun pre => List.ofFn pre ∈ entry.2.2.2) ∧
      entry.2.2.2.length ≤ _
  rw [originalMarginalHigherClassEntryProgram_at_run]
  refine ⟨rfl, ?_, hlen, houtputSound, ?_, ?_, hbound⟩
  · exact (physicalRayVector_ofFn_source P L
      source.val classId).symm
  · rw [hfiber]
    exact hpreservesClass
  · rw [hfiber]
    exact hclassFrame

/-- Under the paper's Block Orthogonality, the higher-class sweep produces packets with the
    occupied-packet properties. -/
theorem originalMarginalHigherClassSweepProgram_at_properties_of_paperBO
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
    (∀ entry ∈ entries,
      entry.2.1 = List.ofFn (packet.vector entry.1) ∧
      entry.2.2.1.length =
        originalMarginalPrefixArity P L
          source.val.val.1 ∧
      (∀ row ∈ entry.2.2.2,
        row.length =
          originalMarginalPrefixArity P L
            source.val.val.1) ∧
      (∀ row ∈ entry.2.2.2,
        ∃ witness : Fin
            (originalMarginalPrefixArity P L
              source.val.val.1) → Fin d,
          List.ofFn witness = row ∧
            packet.label witness = some entry.1) ∧
      PreservesRelation operation
        (fun pre => packet.label pre = some entry.1) ∧
      MalTsevFrame
        (fun pre => packet.label pre = some entry.1)
        (fun pre => List.ofFn pre ∈ entry.2.2.2) ∧
      entry.2.2.2.length ≤
        originalMarginalPrefixArity P L
          source.val.val.1 * d +
        originalMarginalPrefixArity P L
          source.val.val.1 * d * d) ∧
    (∀ pre : Fin (originalMarginalPrefixArity P L
        source.val.val.1) → Fin d,
      ∀ classId : Fin d, packet.label pre = some classId →
        ∃ entry ∈ entries, entry.1 = classId) := by
  let packet := originalMarginalHigherPacketAt
    P L scalar fallback source.val
      source.property.1 source.property.2
  let entries :=
    (originalMarginalHigherClassSweepProgramAt
      P L scalar fallback operation reset).run
        (source, ((markers, rows), cache))
  constructor
  · intro entry hentry
    rw [originalMarginalHigherClassSweepProgram_at_run]
      at hentry
    obtain ⟨classId, _, hentryEq⟩ :=
      List.mem_map.mp hentry
    subst entry
    have h :=
      originalMarginalHigherClassEntryProgram_at_properties_of_paperBO
        P L hBO scalar fallback operation
        hmalTsev reset source hpositive hpreservesSupport
        markers hlen rows hrows hframe cache hcache
        hclosed hroot classId (hpreservesClass classId)
    rw [originalMarginalHigherClassEntryProgram_at_run]
      at h
    obtain ⟨_, hvector, hmarkers, hsound,
      hpreserves, hclassFrame, hbound⟩ := h
    refine ⟨hvector, hmarkers, ?_, hsound,
      hpreserves, hclassFrame, hbound⟩
    intro row hrow
    obtain ⟨witness, hwitness, _⟩ :=
      hsound row hrow
    rw [← hwitness]
    simp
  · intro pre classId _
    refine ⟨(originalMarginalHigherClassEntryProgramAt
      P L scalar fallback operation reset).run
        ((source, ((markers, rows), cache)), classId),
      ?_, ?_⟩
    · rw [originalMarginalHigherClassSweepProgram_at_run]
      exact List.mem_map.mpr
        ⟨classId, List.mem_finRange classId, rfl⟩
    · rw [originalMarginalHigherClassEntryProgram_at_run]

/-- Under block orthogonality, properties of the nonempty higher packets. -/
theorem originalMarginalHigherNonemptyPackets_at_properties_of_paperBO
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
    let packets :=
      (originalMarginalHigherNonemptyPacketsProgramAt
        P L scalar fallback operation reset).run
          (source, ((markers, rows), cache))
    let classOf := classOfNonemptyFrameState P
      (originalSplitMarginal P L source.val.val.1
        source.property.1)
      packet fallback
    (∀ entry ∈ packets,
      entry.1 = List.ofFn (packet.vector
        (classOf entry.2)) ∧
      entry.2.1.length =
        originalMarginalPrefixArity P L
          source.val.val.1 ∧
      (∀ row ∈ entry.2.2,
        row.length =
          originalMarginalPrefixArity P L
            source.val.val.1) ∧
      PreservesRelation operation
        (fun pre => packet.label pre =
          some (classOf entry.2)) ∧
      MalTsevFrame
        (fun pre => packet.label pre =
          some (classOf entry.2))
        (fun pre => List.ofFn pre ∈ entry.2.2)) ∧
    (∀ (pre : Fin
        (originalMarginalPrefixArity P L
          source.val.val.1) → Fin d)
        (classId : Fin d),
      packet.label pre = some classId →
        ∃ entry ∈ packets,
          classOf entry.2 = classId) ∧
    (packets.flatMap (fun entry => entry.2.2)).length ≤
      d * (originalMarginalPrefixArity P L
        source.val.val.1 * d +
          originalMarginalPrefixArity P L
            source.val.val.1 * d * d) := by
  let packet := originalMarginalHigherPacketAt
    P L scalar fallback source.val
      source.property.1 source.property.2
  let tagged :=
    (originalMarginalHigherClassSweepProgramAt P L scalar
      fallback operation reset).run
        (source, ((markers, rows), cache))
  obtain ⟨hentries, hcover⟩ :=
    originalMarginalHigherClassSweepProgram_at_properties_of_paperBO
      P L hBO scalar fallback operation
      hmalTsev reset source hpositive hpreservesSupport
      markers hlen rows hrows hframe cache hcache
      hclosed hroot hpreservesClass
  have htagged := taggedNonemptyPackets_properties
    P (originalSplitMarginal P L source.val.val.1
      source.property.1)
    packet fallback operation tagged
    (by
      intro taggedEntry htag
      have hp := hentries taggedEntry htag
      exact ⟨hp.1, hp.2.1, hp.2.2.1,
        hp.2.2.2.1, hp.2.2.2.2.1,
        hp.2.2.2.2.2.1⟩)
    hcover
  let bound := originalMarginalPrefixArity P L
    source.val.val.1 * d +
      originalMarginalPrefixArity P L
        source.val.val.1 * d * d
  have htaggedRows : ∀ entry ∈ tagged,
      entry.2.2.2.length ≤ bound := by
    intro entry hentry
    exact (hentries entry hentry).2.2.2.2.2.2
  have hrows := taggedNonemptyPackets_rowCount_le
    P tagged bound htaggedRows
  have hsize : tagged.length = d :=
    originalMarginalHigherClassSweepProgram_at_length
      P L scalar fallback operation reset
        (source, ((markers, rows), cache))
  have hrows' :
      (((tagged.filter fun entry =>
          !entry.2.2.2.isEmpty).map Prod.snd).flatMap
            (fun entry => entry.2.2)).length ≤
        d * bound := by
    exact hrows.trans_eq
      (congrArg (fun count => count * bound) hsize)
  simpa only [originalMarginalHigherNonemptyPacketsProgram_at_run]
    using ⟨htagged.1, htagged.2, hrows'⟩

end SymPlGH.Problem.CaiChen
