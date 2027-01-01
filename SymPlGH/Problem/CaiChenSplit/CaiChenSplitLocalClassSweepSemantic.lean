module

public import SymPlGH.Problem.CaiChenSplit.CaiChenSplitLocalClassSweepProgram

/-!
# Semantics of the split-certified tagged class sweep

Every tagged entry has the physical representative and a complete
frame of its higher marginal ray class. Every numeric class name is
queried. The ambient support frame, faithful cache, and preservation
certificates remain hypotheses of this theorem.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The sweep prints one sound tagged entry per numeric class name;
every supported higher row has an entry with its packet label. -/
theorem originalMarginalHigherClassSweepProgram_at_properties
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
      originalMarginalHigherClassEntryProgram_at_properties
        P L certificate scalar fallback operation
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

end SymPlGH.Problem.CaiChen
