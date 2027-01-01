module

public import SymPlGH.Problem.CaiChenSplit.CaiChenSplitLocalClassEntryProgram

/-!
# The tagged entry agrees with the split-local higher packet

The physical vector is the table row at the selected class name.
The costed frame uses the same class label as the local packet.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- One tagged physical entry has the packet vector, sound class
rows, a Mal'tsev class frame, and a polynomial row bound. The
ambient support frame, cache, and preservation resources remain
explicit. -/
theorem originalMarginalHigherClassEntryProgram_at_properties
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
    originalMarginalRayClassFullFrameProgram_at_properties
      P L certificate scalar fallback operation hmalTsev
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

end SymPlGH.Problem.CaiChen
