module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidSuccessorRootCoverage
public import SymPlGH.Problem.CaiChenClass.CaiChenClassFrameSourceSemantic
public import SymPlGH.Problem.CaiChen.CaiChenMarginalClassPreservation
public import SymPlGH.Problem.CaiChen.CaiChenSelectedSwapWordPartition

/-!
# Source-paid class frame from an exact successor ray table

The complete ray table has been printed from a runtime packet stack.
Its scalar-free table certificate supplies the fixed class-label
oracle. The generic class-frame program can therefore run
on the same stack-bearing source without a row-scalar Program whose
input omits the stack.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured


/-- The exact weighted-ray table printed at one source-paid
successor split, with only its physical bytes encoded. -/
abbrev SourcePaidSuccessorCompleteRayTable
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :=
  {table : RayClassTableContext P
      (SourcePaidPacketStackSource P L fallback operation) //
    IsCompleteRayClassTable P
      (sourcePaidSuccessorPrefixArity P L fallback operation)
      (SourcePaidSuccessorRowSupported P L fallback operation)
      (sourcePaidSuccessorRowValue P L fallback operation)
      table}

/-- The bit encoding of complete successor ray tables. -/
noncomputable abbrev sourcePaidSuccessorCompleteRayTableEncoding
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d) :=
  BitEncoding.restrict
    (rayClassTableContextEncoding P
      (sourcePaidPacketStackSourceEncoding P L fallback
        operation))
    (IsCompleteRayClassTable P
      (sourcePaidSuccessorPrefixArity P L fallback operation)
      (SourcePaidSuccessorRowSupported P L fallback operation)
      (sourcePaidSuccessorRowValue P L fallback operation))

/-- One costed class-frame printer from the actual stack-bearing
complete ray table, ambient support frame, exact type cache and
numeric class name. The fixed row printer evaluates queried rows
from that same packet stack. -/
noncomputable def sourcePaidSuccessorClassFrameProgram
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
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
          operation)) d) :
    Program
      (ClassFrameSource
        (SourcePaidSuccessorCompleteRayTable P L fallback
          operation) d)
      (List (List (Fin d)))
      (classFrameSourceEncoding
        (sourcePaidSuccessorCompleteRayTableEncoding P L
          fallback operation) d)
      (listBitEncoding
        (listBitEncoding (finBitEncoding d))) :=
  classFrameSourceProgram
    (sourcePaidSuccessorCompleteRayTableEncoding P L fallback
      operation)
    d fallback operation
    (fun table => sourcePaidSuccessorPrefixArity P L fallback
      operation table.val.1)
    (fun table tuple => SourcePaidSuccessorRowSupported P L
      fallback operation table.val.1 tuple)
    (suppliedRayClassLabel P
      (sourcePaidPacketStackSourceEncoding P L fallback
        operation)
      (sourcePaidSuccessorRowProgram P L fallback operation
        capConstant capExponent) default)
    (sourcePaidSuccessorSuppliedRayLabelOracle P L fallback
      operation default capConstant capExponent hexactRow)
    reset

/-- Every numeric class of a complete stack-aware successor table
is preserved by the common Mal'tsev operation. The proof uses the
realized marginal's nonzero row-ray relation and the exact label
law, so it does not require an old row-scalar client. -/
theorem sourcePaidSuccessorCompleteRayClassFiber_preserves
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hfinite : L.FiniteFrameAt (d * d))
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (hcommon : ∀ (n : ℕ)
      (relation : (Fin n → Fin d) → Prop),
      NonplanarPPRelation P L n relation →
        PreservesRelation operation relation)
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (table : SourcePaidSuccessorCompleteRayTable P L fallback
      operation)
    (hcount :
      (sourcePaidSuccessorPrefixArity P L fallback operation
        table.val.1 + 1) + table.val.1.val.2.length =
          table.val.1.val.1.val.variableCount)
    (hrow : ∀ pre,
      SourcePaidSuccessorRowSupported P L fallback operation
        table.val.1 pre →
      (sourcePaidSuccessorRowProgram P L fallback operation
        capConstant capExponent).run
          (table.val.1, List.ofFn pre) =
        List.ofFn (sourcePaidSuccessorRowValue P L fallback
          operation table.val.1 pre))
    (classId : Fin d) :
    PreservesRelation operation
      (LabelledClassFiber
        (SourcePaidSuccessorRowSupported P L fallback
          operation table.val.1)
        (suppliedRayClassLabel P
          (sourcePaidPacketStackSourceEncoding P L fallback
            operation)
          (sourcePaidSuccessorRowProgram P L fallback
            operation capConstant capExponent) default table)
        classId) := by
  let source := table.val.1
  let base : CheckedRawCSP L × ℕ :=
    (source.val.1, source.val.2.length)
  let arity := sourcePaidSuccessorPrefixArity P L fallback
    operation source
  let f := originalSplitMarginal P L base hcount
  let label : (Fin arity → Fin d) → Fin d :=
    suppliedRayClassLabel P
      (sourcePaidPacketStackSourceEncoding P L fallback
        operation)
      (sourcePaidSuccessorRowProgram P L fallback operation
        capConstant capExponent) default table
  have hreal : NonplanarRealizable L (arity + 1) f :=
    originalSplitMarginal_realizable P L base hcount
  have hphase : PreservesRelation operation
      (NonplanarNonzeroRowRayRelation P f) :=
    hcommon (arity + arity) _
      (hreal.nonzeroRowRayRelation_pp P L hfinite)
  have hrowEq (pre : Fin arity → Fin d) :
      sourcePaidSuccessorRowValue P L fallback operation
        source pre = nonplanarRowVector f pre :=
    originalSplitMarginal_row P L base hcount pre
  have hlabels : ∀ first second,
      nonplanarRowVector f first ≠ 0 →
      nonplanarRowVector f second ≠ 0 →
      (label first = label second ↔
        projectiveRay P.K
          (nonplanarRowVector f first) =
        projectiveRay P.K
          (nonplanarRowVector f second)) := by
    intro first second hfirst hsecond
    have hfirst' : SourcePaidSuccessorRowSupported P L fallback
        operation source first := by
      change sourcePaidSuccessorRowValue P L fallback operation
        source first ≠ 0
      exact (hrowEq first).symm ▸ hfirst
    have hsecond' : SourcePaidSuccessorRowSupported P L fallback
        operation source second := by
      change sourcePaidSuccessorRowValue P L fallback operation
        source second ≠ 0
      exact (hrowEq second).symm ▸ hsecond
    have h := sourcePaidSuccessorCompleteRayLabel_eq_iff_ray_eq
      P L fallback operation default capConstant capExponent
      table hrow first second hfirst' hsecond'
    change label first = label second ↔
      projectiveRay P.K
        (sourcePaidSuccessorRowValue P L fallback operation
          source first) =
      projectiveRay P.K
        (sourcePaidSuccessorRowValue P L fallback operation
          source second) at h
    rw [hrowEq first, hrowEq second] at h
    exact h
  have hpreserves := rayLabelFiber_preserves P f operation
    hmalTsev hphase label hlabels classId
  have hfiberEq :
      LabelledClassFiber
        (SourcePaidSuccessorRowSupported P L fallback
          operation source) label classId =
      LabelledClassFiber
        (fun pre => nonplanarRowVector f pre ≠ 0)
        label classId := by
    funext pre
    apply propext
    change (sourcePaidSuccessorRowValue P L fallback operation
      source pre ≠ 0 ∧ label pre = classId) ↔ _
    rw [hrowEq]
    rfl
  rw [hfiberEq]
  exact hpreserves

/-- Type Partition survives every permutation of the successor
prefix coordinates. The fixed stack-aware numeric labels still
classify exactly the ordinary marginal rays. -/
theorem sourcePaidSuccessorCompleteRayLabel_permutedTypePartition
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (certificate : FiniteTypeStructuralCertificate P L)
    (fallback : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (default : Fin d)
    (capConstant capExponent : ℕ)
    (table : SourcePaidSuccessorCompleteRayTable P L fallback
      operation)
    (hcount :
      (sourcePaidSuccessorPrefixArity P L fallback operation
        table.val.1 + 1) + table.val.1.val.2.length =
          table.val.1.val.1.val.variableCount)
    (hrow : ∀ pre,
      SourcePaidSuccessorRowSupported P L fallback operation
        table.val.1 pre →
      (sourcePaidSuccessorRowProgram P L fallback operation
        capConstant capExponent).run
          (table.val.1, List.ofFn pre) =
        List.ofFn (sourcePaidSuccessorRowValue P L fallback
          operation table.val.1 pre))
    (permutation : Equiv.Perm
      (Fin (sourcePaidSuccessorPrefixArity P L fallback
        operation table.val.1))) :
    IsPrefixTypePartition
      (fun row => SourcePaidSuccessorRowSupported P L fallback
        operation table.val.1 (row ∘ permutation))
      (fun row => suppliedRayClassLabel P
        (sourcePaidPacketStackSourceEncoding P L fallback
          operation)
        (sourcePaidSuccessorRowProgram P L fallback operation
          capConstant capExponent) default table
          (row ∘ permutation)) := by
  let source := table.val.1
  let base : CheckedRawCSP L × ℕ :=
    (source.val.1, source.val.2.length)
  let arity := sourcePaidSuccessorPrefixArity P L fallback
    operation source
  let f := originalSplitMarginal P L base hcount
  let label : (Fin arity → Fin d) → Fin d :=
    suppliedRayClassLabel P
      (sourcePaidPacketStackSourceEncoding P L fallback
        operation)
      (sourcePaidSuccessorRowProgram P L fallback operation
        capConstant capExponent) default table
  have hreal : NonplanarRealizable L (arity + 1) f :=
    originalSplitMarginal_realizable P L base hcount
  have hrowEq (pre : Fin arity → Fin d) :
      sourcePaidSuccessorRowValue P L fallback operation
        source pre = nonplanarRowVector f pre :=
    originalSplitMarginal_row P L base hcount pre
  have hlabel : ∀ first second,
      nonplanarRowVector f first ≠ 0 →
      nonplanarRowVector f second ≠ 0 →
      (label first = label second ↔
        nonplanarRowRayClass P f first =
          nonplanarRowRayClass P f second) := by
    intro first second hfirst hsecond
    have hfirst' : SourcePaidSuccessorRowSupported P L fallback
        operation source first := by
      change sourcePaidSuccessorRowValue P L fallback operation
        source first ≠ 0
      exact (hrowEq first).symm ▸ hfirst
    have hsecond' : SourcePaidSuccessorRowSupported P L fallback
        operation source second := by
      change sourcePaidSuccessorRowValue P L fallback operation
        source second ≠ 0
      exact (hrowEq second).symm ▸ hsecond
    have h := sourcePaidSuccessorCompleteRayLabel_eq_iff_ray_eq
      P L fallback operation default capConstant capExponent
      table hrow first second hfirst' hsecond'
    rw [hrowEq first, hrowEq second] at h
    constructor
    · intro hsame
      apply Subtype.ext
      exact h.mp hsame
    · intro hsame
      exact h.mpr (congrArg Subtype.val hsame)
  have hpartition :=
    certificate.rowPermutedIsPrefixTypePartition P L f hreal
      label hlabel permutation
  have hsupportEq :
      SourcePaidSuccessorRowSupported P L fallback operation
        source =
      (fun pre => nonplanarRowVector f pre ≠ 0) := by
    funext pre
    apply propext
    change (sourcePaidSuccessorRowValue P L fallback operation
      source pre ≠ 0) ↔ _
    rw [hrowEq]
  change IsPrefixTypePartition
    (fun row => SourcePaidSuccessorRowSupported P L fallback
      operation source (row ∘ permutation)) _
  rw [hsupportEq]
  exact hpartition

/-- A complete source-paid successor table and certified ambient
frame print a polynomial-size Mal'tsev frame for one numeric ray
class. The row printer remains uniform in the runtime packet stack. -/
theorem sourcePaidSuccessorClassFrameProgram_properties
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
            capConstant capExponent) default table) 0)
    (classId : Fin d) :
    let fiber := LabelledClassFiber
      (SourcePaidSuccessorRowSupported P L fallback operation
        table.val.1)
      (suppliedRayClassLabel P
        (sourcePaidPacketStackSourceEncoding P L fallback
          operation)
        (sourcePaidSuccessorRowProgram P L fallback operation
          capConstant capExponent) default table)
      classId
    let output := (sourcePaidSuccessorClassFrameProgram P L
      fallback operation default capConstant capExponent
      hexactRow reset).run
        ((table, ((markers, rows), cache)), classId)
    (∀ row ∈ output,
      ∃ witness : Fin (sourcePaidSuccessorPrefixArity P L
        fallback operation table.val.1) → Fin d,
        List.ofFn witness = row ∧ fiber witness) ∧
    (∀ (index : Fin (sourcePaidSuccessorPrefixArity P L
          fallback operation table.val.1))
        (first second : Fin (sourcePaidSuccessorPrefixArity
          P L fallback operation table.val.1) → Fin d),
      fiber first → fiber second →
      (∀ earlier : Fin (sourcePaidSuccessorPrefixArity P L
        fallback operation table.val.1),
        earlier.val < index.val →
          first earlier = second earlier) →
      ∃ witnessFirst witnessSecond,
        List.ofFn witnessFirst ∈ output ∧
        List.ofFn witnessSecond ∈ output ∧
        witnessFirst index = first index ∧
        witnessSecond index = second index ∧
        ∀ earlier : Fin (sourcePaidSuccessorPrefixArity P L
          fallback operation table.val.1),
          earlier.val < index.val →
            witnessFirst earlier = witnessSecond earlier) ∧
    output.length ≤
      sourcePaidSuccessorPrefixArity P L fallback operation
        table.val.1 * d +
      sourcePaidSuccessorPrefixArity P L fallback operation
        table.val.1 * d * d ∧
    MalTsevFrame fiber
      (fun tuple => List.ofFn tuple ∈ output) := by
  let arity : SourcePaidSuccessorCompleteRayTable P L
      fallback operation → ℕ :=
    fun table => sourcePaidSuccessorPrefixArity P L fallback
      operation table.val.1
  let support : (table : SourcePaidSuccessorCompleteRayTable
      P L fallback operation) →
      (Fin (arity table) → Fin d) → Prop :=
    fun table pre => SourcePaidSuccessorRowSupported P L
      fallback operation table.val.1 pre
  let label : (table : SourcePaidSuccessorCompleteRayTable P L
      fallback operation) →
      (Fin (arity table) → Fin d) → Fin d :=
    fun table pre => suppliedRayClassLabel P
      (sourcePaidPacketStackSourceEncoding P L fallback
        operation)
      (sourcePaidSuccessorRowProgram P L fallback operation
        capConstant capExponent) default table pre
  let oracle := sourcePaidSuccessorSuppliedRayLabelOracle P L
    fallback operation default capConstant capExponent
    hexactRow
  have hrow : ∀ pre, support table pre →
      (sourcePaidSuccessorRowProgram P L fallback operation
        capConstant capExponent).run
          (table.val.1, List.ofFn pre) =
        List.ofFn (sourcePaidSuccessorRowValue P L fallback
          operation table.val.1 pre) := by
    intro pre hpre
    exact sourcePaidSuccessorRowProgram_exact_on_support
      P L fallback operation capConstant capExponent
      hexactRow table.val.1 pre hpre
  have hpartition : IsPrefixTypePartition
      (support table) (label table) :=
    sourcePaidSuccessorCompleteRayLabel_typePartition
      P L certificate fallback operation default
      capConstant capExponent table hcount hrow
  have hmovedPartition : ∀ chosen : Fin (arity table),
      IsPrefixTypePartition
        (AdjacentSwapRelationSequence (support table)
          (selectedSwapWordPositionsPositive
            hpositive chosen))
        (fun tuple => label table
          (inverseTypedSwapSequence
            (selectedSwapWordPositionsPositive
              hpositive chosen) tuple)) := by
    intro chosen
    rw [selectedSwapWordPositionsPositive_relation_eq_swap,
      selectedSwapWordPositionsPositive_label_eq_swap]
    exact sourcePaidSuccessorCompleteRayLabel_permutedTypePartition
      P L certificate fallback operation default
      capConstant capExponent table hcount hrow
      (Equiv.swap ⟨0, hpositive⟩ chosen)
  have hpreservesSupport : PreservesRelation operation
      (support table) := by
    change PreservesRelation operation
      (OriginalMarginalRowSupported P L
        (table.val.1.val.1, table.val.1.val.2.length))
    exact originalMarginalRowSupported_preserves_of_commonOperation
      P L operation hcommon
        (table.val.1.val.1, table.val.1.val.2.length)
        hcount
  have hpreservesClass : PreservesRelation operation
      (LabelledClassFiber (support table)
        (label table) classId) :=
    sourcePaidSuccessorCompleteRayClassFiber_preserves
      P L hfinite fallback operation hmalTsev hcommon
      default capConstant capExponent table hcount hrow
      classId
  obtain ⟨hsound, hpair, hclassFrame⟩ :=
    classFrameSourceProgram_sound_pair_frame
      (sourcePaidSuccessorCompleteRayTableEncoding P L
        fallback operation)
      d fallback operation hmalTsev arity support label
      oracle reset table hpositive hpreservesSupport
      hpartition markers hlen rows hrows hframe cache
      hcache hclosed hroot classId hpreservesClass
      hmovedPartition
  have hbound := classFrameSourceProgram_length_le
    (sourcePaidSuccessorCompleteRayTableEncoding P L
      fallback operation)
    d fallback operation arity support label oracle
    reset table markers rows cache classId
  have hbound' :
      ((sourcePaidSuccessorClassFrameProgram P L fallback
        operation default capConstant capExponent hexactRow
        reset).run
          ((table, ((markers, rows), cache)),
            classId)).length ≤
      sourcePaidSuccessorPrefixArity P L fallback operation
        table.val.1 * d +
      sourcePaidSuccessorPrefixArity P L fallback operation
        table.val.1 * d * d := by
    change ((classFrameSourceProgram
      (sourcePaidSuccessorCompleteRayTableEncoding P L
        fallback operation)
      d fallback operation arity support label oracle
      reset).run
        ((table, ((markers, rows), cache)),
          classId)).length ≤ _
    simpa only [hlen] using hbound
  exact ⟨hsound, hpair, hbound', hclassFrame⟩

end SymPlGH.Problem.CaiChen
