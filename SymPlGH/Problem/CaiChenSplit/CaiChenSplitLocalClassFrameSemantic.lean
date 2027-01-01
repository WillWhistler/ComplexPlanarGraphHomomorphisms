module

public import SymPlGH.Problem.CaiChenSplit.CaiChenSplitLocalPermutedPartition

/-!
# One split-certified physical ray-class frame

The class-frame source reads one completed ray table, ambient
Mal'tsev support frame, original-order type cache, and class name.
The finite-type certificate supplies Type Partition in every
selected coordinate order. Preservation of support and of the
selected class remain explicit inputs.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- One costed class-frame run prints sound rows, covers required
coordinate pairs, and forms a Mal'tsev frame with a polynomial row
count, using scalar exactness only at the table's own split. -/
theorem originalMarginalRayClassFullFrameProgram_at_properties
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
        originalMarginalPrefixArity P L
          source.val.val.1)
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
    let fiber := OriginalMarginalRayClassFiber
      P L scalar fallback source.val classId
    let output :=
      (originalMarginalRayClassFullFrameProgramAt
        P L scalar fallback operation reset).run
          ((source, ((markers, rows), cache)), classId)
    (∀ row ∈ output,
      ∃ witness : Fin
          (originalMarginalPrefixArity P L
            source.val.val.1) → Fin d,
        List.ofFn witness = row ∧ fiber witness) ∧
    (∀ (index : Fin
          (originalMarginalPrefixArity P L
            source.val.val.1))
        (first second : Fin
          (originalMarginalPrefixArity P L
            source.val.val.1) → Fin d),
      fiber first → fiber second →
      (∀ earlier : Fin
          (originalMarginalPrefixArity P L
            source.val.val.1),
        earlier.val < index.val →
          first earlier = second earlier) →
      ∃ witnessFirst witnessSecond,
        List.ofFn witnessFirst ∈ output ∧
        List.ofFn witnessSecond ∈ output ∧
        witnessFirst index = first index ∧
        witnessSecond index = second index ∧
        ∀ earlier : Fin
          (originalMarginalPrefixArity P L
            source.val.val.1),
          earlier.val < index.val →
            witnessFirst earlier = witnessSecond earlier) ∧
    output.length ≤
      originalMarginalPrefixArity P L
        source.val.val.1 * d +
      originalMarginalPrefixArity P L
        source.val.val.1 * d * d ∧
    MalTsevFrame fiber
      (fun tuple => List.ofFn tuple ∈ output) := by
  let arity : ExactOriginalRaySource P L scalar → ℕ :=
    fun source => originalMarginalPrefixArity P L
      source.val.val.1
  let support : (source : ExactOriginalRaySource P L scalar) →
      (Fin (arity source) → Fin d) → Prop :=
    fun source pre => OriginalMarginalRowSupported P L
      source.val.val.1 pre
  let label : (source : ExactOriginalRaySource P L scalar) →
      (Fin (arity source) → Fin d) → Fin d :=
    fun source pre => suppliedRayClassLabel P
      (prodBitEncoding (checkedRawCSPBitEncoding L)
        natBitEncoding)
      (originalMarginalCoordinateRowProgram P L scalar)
      fallback source.val pre
  let oracle := originalMarginalRayLabelOracleAt
    P L scalar fallback
  have hpartition : IsPrefixTypePartition
      (support source) (label source) :=
    originalMarginalSuppliedRayLabel_typePartition_at
      P L certificate scalar fallback source.val
      source.property.1 source.property.2
  have hmovedPartition : ∀ chosen : Fin (arity source),
      IsPrefixTypePartition
        (AdjacentSwapRelationSequence (support source)
          (selectedSwapWordPositionsPositive
            hpositive chosen))
        (fun tuple => label source
          (inverseTypedSwapSequence
            (selectedSwapWordPositionsPositive
              hpositive chosen) tuple)) := by
    intro chosen
    rw [selectedSwapWordPositionsPositive_relation_eq_swap,
      selectedSwapWordPositionsPositive_label_eq_swap]
    exact originalMarginalSuppliedRayLabel_permutedTypePartition_at
      P L certificate scalar fallback source
      (Equiv.swap ⟨0, hpositive⟩ chosen)
  obtain ⟨hsound, hpair, hclassFrame⟩ :=
    classFrameSourceProgram_sound_pair_frame
      (exactOriginalRaySourceEncoding P L scalar)
      d fallback operation hmalTsev arity support label
      oracle reset source hpositive hpreservesSupport
      hpartition markers hlen rows hrows hframe cache
      hcache hclosed hroot classId hpreservesClass
      hmovedPartition
  have hbound := classFrameSourceProgram_length_le
    (exactOriginalRaySourceEncoding P L scalar)
    d fallback operation arity support label oracle
    reset source markers rows cache classId
  have hbound' :
      ((originalMarginalRayClassFullFrameProgramAt
        P L scalar fallback operation reset).run
          ((source, ((markers, rows), cache)),
            classId)).length ≤
      originalMarginalPrefixArity P L
        source.val.val.1 * d +
        originalMarginalPrefixArity P L
          source.val.val.1 * d * d := by
    change ((classFrameSourceProgram
      (exactOriginalRaySourceEncoding P L scalar)
      d fallback operation arity support label oracle
      reset).run
        ((source, ((markers, rows), cache)),
          classId)).length ≤ _
    simpa only [hlen] using hbound
  exact ⟨hsound, hpair, hbound', hclassFrame⟩

end SymPlGH.Problem.CaiChen
