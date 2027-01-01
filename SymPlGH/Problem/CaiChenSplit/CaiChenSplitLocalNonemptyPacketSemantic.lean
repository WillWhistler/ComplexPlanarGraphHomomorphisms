module

public import SymPlGH.Problem.CaiChenSplit.CaiChenSplitLocalNonemptyPacketProgram
public import SymPlGH.Problem.CaiChen.CaiChenTaggedClassPacketErasure

/-!
# Occupied class packets at one scalar split

The filtered program supplies the untagged packet facts needed by
the descending frame construction. Every supported class remains
represented, and the total printed row count has a source-paid
bound from the fixed-domain tagged sweep.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The filtered source-paid packets have sound class frames, cover
every supported higher row, and print polynomially many rows. -/
theorem originalMarginalHigherNonemptyPackets_at_properties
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
    originalMarginalHigherClassSweepProgram_at_properties
      P L certificate scalar fallback operation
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
