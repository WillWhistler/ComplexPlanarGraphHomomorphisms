module

public import SymPlGH.Problem.CaiChenSplit.CaiChenSplitLocalNonemptyPacketSemantic
public import SymPlGH.Problem.CaiChenSource.CaiChenSourceBuiltHigherDescending

/-!
# One descending frame step from split-certified packets

The filtered physical packets feed the survivor, union, and final
coordinate projection programs. The lower marginal support needs
its own preservation premise. The scalar client is exact only at the
encoded higher split.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- The occupied packets from a certified higher split give a
Mal'tsev frame for the next original weighted marginal's nonzero
row support. -/
theorem originalMarginalHigherNonemptyPackets_at_descendingFrame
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
    let packets :=
      (originalMarginalHigherNonemptyPacketsProgramAt
        P L scalar fallback operation reset).run
          (source, ((markers, rows), cache))
    let selected := (survivingClassStatesProgram P).run
      packets
    let functionRows :=
      (unionExpandedFrameProgram d fallback operation).run
        (markers, selected)
    let rowRows :=
      (malTsevDropLastFrameProgram d).run functionRows
    MalTsevFrame
      (fun pre : Fin rowArity → Fin d =>
        nonplanarRowVector
          (input.val.nonplanarMarginal L input.property
            (rowArity + 1) (suffix + 1) hlow)
          pre ≠ 0)
      (fun pre => List.ofFn pre ∈ rowRows) := by
  dsimp only
  have hpositive : 0 <
      originalMarginalPrefixArity P L
        source.val.val.1 := by
    rw [hbase, originalMarginalPrefixArity_eq_highSplit
      P L input rowArity suffix hhigh]
    omega
  obtain ⟨hpackets, hcover, _⟩ :=
    originalMarginalHigherNonemptyPackets_at_properties
      P L certificate scalar fallback operation
      hmalTsev reset source hpositive hpreservesSupport
      markers hlen rows hrows hframe cache hcache
      hclosed hroot hpreservesClass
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
  have hprefix : originalMarginalPrefixArity P L
      source.val.val.1 = rowArity + 1 := by
    rw [hbase]
    exact originalMarginalPrefixArity_eq_highSplit
      P L input rowArity suffix hhigh
  have hmarkers : markers.length = rowArity + 1 :=
    hlen.trans hprefix
  have hfunction : HEq
      (originalSplitMarginal P L source.val.val.1
        source.property.1)
      (input.val.nonplanarMarginal L input.property
        ((rowArity + 1) + 1) suffix hhigh) :=
    originalSplitMarginal_heq_of_base P L source.val
      input rowArity suffix hbase hhigh source.property.1
  let transported := packet.ofHEq P hprefix hfunction
  obtain ⟨hpackets', hcover'⟩ :=
    higherPacketFacts_ofHEq P hprefix hfunction
      packet operation classOf packets hpackets hcover
  exact descendingOriginalMarginalRowFrame_of_higherPackets
    P L input rowArity suffix hhigh hlow transported
    fallback operation hmalTsev hpreservesLower classOf
    packets hpackets' hcover' markers hmarkers

end SymPlGH.Problem.CaiChen
