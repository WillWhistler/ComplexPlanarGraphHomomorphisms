module

public import SymPlGH.Problem.CaiChenSource.CaiChenSourcePaidSuccessorFreshTypeCache
public import SymPlGH.Problem.CaiChenPaper.CaiChenPaperBOSourcePaidSuccessorClassFrame

/-!
# Source-paid successor cache under paper BO

The same fixed physical cache program uses the type partition of
realized row rays supplied by paper BO. Its output size remains
bounded by the original checked CSP.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured


/-- Under the paper's Block Orthogonality, the successor type cache is valid. -/
theorem sourcePaidSuccessorFreshTypeCacheProgram_valid_of_paperBO
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (hBO : HasPaperPurifiedBO P L)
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
    (hmalTsev : IsMalTsev operation)
    (reset : PhysicalTypeSearchFullState
      (SourcePaidSuccessorCompleteRayTable P L fallback
        operation) d)
    (table : SourcePaidSuccessorCompleteRayTable P L fallback
      operation)
    (hcount :
      (sourcePaidSuccessorPrefixArity P L fallback operation
        table.val.1 + 1) + table.val.1.val.2.length =
          table.val.1.val.1.val.variableCount)
    (hpreserves : PreservesRelation operation
      (SourcePaidSuccessorRowSupported P L fallback operation
        table.val.1))
    (markers : List Unit)
    (hlen : markers.length =
      sourcePaidSuccessorPrefixArity P L fallback operation
        table.val.1)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows,
      row.length = sourcePaidSuccessorPrefixArity P L fallback
        operation table.val.1)
    (hframe : MalTsevFrame
      (SourcePaidSuccessorRowSupported P L fallback operation
        table.val.1)
      (fun tuple => List.ofFn tuple ∈ rows)) :
    let cache := (sourcePaidSuccessorFreshTypeCacheProgram P L
      fallback operation default capConstant capExponent
      hexactRow reset).run (table, (markers, rows))
    let support := SourcePaidSuccessorRowSupported P L fallback
      operation table.val.1
    let label := suppliedRayClassLabel P
      (sourcePaidPacketStackSourceEncoding P L fallback operation)
      (sourcePaidSuccessorRowProgram P L fallback operation
        capConstant capExponent) default table
    IsFaithfulPhysicalTypeCache support label cache ∧
      IsSuccessorClosedTypeList support label
        (physicalKnownTypes cache) ∧
      physicalKnownTypes cache
        ⟨0, Nat.zero_lt_succ
          (sourcePaidSuccessorPrefixArity P L fallback
            operation table.val.1)⟩ =
        levelTypes support label 0 := by
  let C := sourcePaidSuccessorCompleteRayTableEncoding P L
    fallback operation
  let arity := fun table : SourcePaidSuccessorCompleteRayTable
    P L fallback operation =>
      sourcePaidSuccessorPrefixArity P L fallback operation
        table.val.1
  let support := fun table : SourcePaidSuccessorCompleteRayTable
    P L fallback operation =>
      SourcePaidSuccessorRowSupported P L fallback operation
        table.val.1
  let label : (table : SourcePaidSuccessorCompleteRayTable P L
      fallback operation) →
      (Fin (arity table) → Fin d) → Fin d :=
    suppliedRayClassLabel P
      (sourcePaidPacketStackSourceEncoding P L fallback operation)
      (sourcePaidSuccessorRowProgram P L fallback operation
        capConstant capExponent) default
  let oracle := sourcePaidSuccessorSuppliedRayLabelOracle P L
    fallback operation default capConstant capExponent hexactRow
  let initial := (physicalTypeInitialStateProgram C d).run
    (table, (markers, rows))
  let result := (physicalTypeBudgetedSearchProgram C d default
    operation arity support label oracle reset).run initial
  have hrow : ∀ pre, support table pre →
      (sourcePaidSuccessorRowProgram P L fallback operation
        capConstant capExponent).run
          (table.val.1, List.ofFn pre) =
        List.ofFn (sourcePaidSuccessorRowValue P L fallback
          operation table.val.1 pre) := by
    intro pre hpre
    exact sourcePaidSuccessorRowProgram_exact_on_support P L
      fallback operation capConstant capExponent hexactRow
      table.val.1 pre hpre
  have hpartition : IsPrefixTypePartition
      (support table) (label table) :=
    sourcePaidSuccessorCompleteRayLabel_typePartition_of_paperBO
      P L hBO fallback operation default
      capConstant capExponent table hcount hrow
  have hfaithful : IsFaithfulPhysicalTypeCache
      (support table) (label table) result.2.2.1.2 :=
    physicalTypeBudgetedSearchProgram_initial_cache_faithful
      C d default operation hmalTsev arity support label
      oracle reset table hpreserves hpartition markers hlen
      rows hrows hframe
  have hlevels : ∀ level : Fin (arity table + 1),
      physicalKnownTypes result.2.2.1.2 level =
        levelTypes (support table) (label table) level.val :=
    physicalTypeBudgetedSearchProgram_initial_cache_complete
      C d default operation hmalTsev arity support label
      oracle reset table hpreserves hpartition markers hlen
      rows hrows hframe
  dsimp only
  rw [sourcePaidSuccessorFreshTypeCacheProgram_run]
  refine ⟨hfaithful, ?_, hlevels
    ⟨0, Nat.zero_lt_succ (arity table)⟩⟩
  intro level parent _ child hchild _
  rw [hlevels level.succ]
  exact hchild

end SymPlGH.Problem.CaiChen
