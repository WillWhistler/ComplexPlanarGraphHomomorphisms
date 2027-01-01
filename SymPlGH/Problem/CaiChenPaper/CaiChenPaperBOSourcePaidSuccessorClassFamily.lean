module

public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourcePaidSuccessorClassFrame
public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidSuccessorHigherPacket
public import SymPlGH.Problem.CaiChen.CaiChenHigherClassPacketSelectorSemantic

/-!
# Physical higher-class family under paper BO

The stack-aware sweep prints one tagged entry for every numeric ray
class. Each occupied class has a preserved Mal'tsev frame and a
nonzero representative vector in the actual suffix marginal.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured


/-- Under block orthogonality, the successor class sweep is a physical family. -/
theorem sourcePaidSuccessorClassSweep_isPhysicalFamily_of_paperBO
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
    let entries := (sourcePaidSuccessorClassSweepProgram P L
      fallback operation default capConstant capExponent
      hexactRow reset).run
        (table, ((markers, rows), cache))
    IsPhysicalHigherClassEntryFamily P
      (originalSplitMarginal P L
        (table.val.1.val.1, table.val.1.val.2.length)
        hcount) packet operation entries := by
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
  let entries := (sourcePaidSuccessorClassSweepProgram P L
    fallback operation default capConstant capExponent
    hexactRow reset).run (table, ((markers, rows), cache))
  refine ⟨?_, ?_, ?_⟩
  · intro entry hentry
    rw [sourcePaidSuccessorClassSweepProgram_run] at hentry
    obtain ⟨classId, _, hentryEq⟩ := List.mem_map.mp hentry
    subst entry
    obtain ⟨hsound, _, _, hclassFrame⟩ :=
      sourcePaidSuccessorClassFrameProgram_properties_of_paperBO
        P L hBO fallback operation
        hmalTsev hcommon default capConstant capExponent
        hexactRow reset table hcount hpositive markers
        hlen rows hrows hframe cache hcache hclosed hroot
        classId
    have hpreservesClass :=
      sourcePaidSuccessorCompleteRayClassFiber_preserves_of_paperBO
        P L hBO fallback operation hmalTsev hcommon
        default capConstant capExponent table hcount hrow
        classId
    rw [sourcePaidSuccessorClassEntryProgram_run]
    refine ⟨?_, hlen, ?_, ?_, ?_⟩
    · exact (sourcePaidSuccessorTable_vector_ofFn P L
        fallback operation table classId).symm
    · intro row hrowMem
      obtain ⟨witness, hwitness, _⟩ :=
        hsound row hrowMem
      rw [← hwitness]
      change (List.ofFn witness).length =
        sourcePaidSuccessorPrefixArity P L fallback operation
          table.val.1
      exact List.length_ofFn
    · have hfiber :
          (fun pre => packet.label pre = some classId) =
          LabelledClassFiber
            (SourcePaidSuccessorRowSupported P L fallback
              operation table.val.1)
            (suppliedRayClassLabel P
              (sourcePaidPacketStackSourceEncoding P L
                fallback operation)
              (sourcePaidSuccessorRowProgram P L fallback
                operation capConstant capExponent)
              default table) classId := by
        funext pre
        exact propext
          (sourcePaidSuccessorHigherPacket_label_iff P L
            fallback operation default capConstant
            capExponent table hcount hrow pre classId)
      rw [hfiber]
      exact hpreservesClass
    · have hfiber :
          (fun pre => packet.label pre = some classId) =
          LabelledClassFiber
            (SourcePaidSuccessorRowSupported P L fallback
              operation table.val.1)
            (suppliedRayClassLabel P
              (sourcePaidPacketStackSourceEncoding P L
                fallback operation)
              (sourcePaidSuccessorRowProgram P L fallback
                operation capConstant capExponent)
              default table) classId := by
        funext pre
        exact propext
          (sourcePaidSuccessorHigherPacket_label_iff P L
            fallback operation default capConstant
            capExponent table hcount hrow pre classId)
      rw [hfiber]
      exact hclassFrame
  · intro pre classId _
    refine ⟨(sourcePaidSuccessorClassEntryProgram P L
      fallback operation default capConstant capExponent
      hexactRow reset).run
        ((table, ((markers, rows), cache)), classId),
      ?_, ?_⟩
    · rw [sourcePaidSuccessorClassSweepProgram_run]
      exact List.mem_map.mpr
        ⟨classId, List.mem_finRange classId, rfl⟩
    · rw [sourcePaidSuccessorClassEntryProgram_run]
  · intro pre classId hlabel
    exact sourcePaidSuccessorHigherPacket_vector_ne_zero_of_label
      P L fallback operation default capConstant
      capExponent table hcount hrow pre classId hlabel

end SymPlGH.Problem.CaiChen
