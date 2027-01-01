module

public import SymPlGH.Problem.CaiChenSplit.CaiChenSplitLocalDescending
public import SymPlGH.Problem.CaiChen.CaiChenOriginalMarginalFreshTypeCache

/-!
# Fresh physical type cache at one certified scalar split

The completed ray table is fixed before type search begins. The
budgeted controller reads its physical source and support frame,
then prints a cache for labels computed by the split-local scalar
client. No cache is an input.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

abbrev LocalCacheEncoding (d : ℕ) :=
  listBitEncoding
    (listBitEncoding
      (listBitEncoding (finBitEncoding d)))

/-- Print a fresh cache for one completed physical ray table with
scalar exactness certified at that table's own marginal split. -/
noncomputable def originalMarginalFreshTypeCacheProgramAt
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (reset : PhysicalTypeSearchFullState
      (ExactOriginalRaySource P L scalar) d) :
    Program
      (ExactOriginalRaySource P L scalar ×
        (List Unit × List (List (Fin d))))
      (List (List (List (Fin d))))
      (prodBitEncoding
        (exactOriginalRaySourceEncoding P L scalar)
        (physicalTypeSearchSourceEncoding d))
      (LocalCacheEncoding d) := by
  let C := exactOriginalRaySourceEncoding P L scalar
  let F := physicalTypeSearchFullStateEncoding C d
  let In := prodBitEncoding C
    (physicalTypeSearchSourceEncoding d)
  let Result := cappedThreadStateEncoding F
  let State := physicalTypeSearchStateEncoding d
  let Cache := LocalCacheEncoding d
  let Stack := physicalTypeStackEncoding d
  let Row := listBitEncoding (finBitEncoding d)
  let StateFields := prodBitEncoding Stack Cache
  let initial : Program _ _ In F :=
    physicalTypeInitialStateProgram C d
  let searched : Program _ _ In Result :=
    (physicalTypeBudgetedSearchProgram C d default
      operation
      (fun source => originalMarginalPrefixArity P L
        source.val.val.1)
      (fun source pre => OriginalMarginalRowSupported P L
        source.val.val.1 pre)
      (fun source pre => suppliedRayClassLabel P
        (prodBitEncoding (checkedRawCSPBitEncoding L)
          natBitEncoding)
        (originalMarginalCoordinateRowProgram P L scalar)
        default source.val pre)
      (originalMarginalRayLabelOracleAt P L scalar default)
      reset).comp initial
  let full : Program _ _ Result F :=
    projectSecond unaryNatBitEncoding F
  let mutable : Program _ _ F State :=
    projectSecond In State
  let stackCache : Program _ _ State StateFields :=
    projectFirst StateFields Row
  let cache : Program _ _ StateFields Cache :=
    projectSecond Stack Cache
  exact cache.comp (stackCache.comp
    (mutable.comp (full.comp searched)))

/-- The fresh type cache at a split is the cache component of the budgeted type search run from the
    initial state. -/
@[simp] theorem originalMarginalFreshTypeCacheProgram_at_run
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (reset : PhysicalTypeSearchFullState
      (ExactOriginalRaySource P L scalar) d)
    (source : ExactOriginalRaySource P L scalar)
    (markers : List Unit)
    (rows : List (List (Fin d))) :
    let C := exactOriginalRaySourceEncoding P L scalar
    let initial :=
      (physicalTypeInitialStateProgram C d).run
        (source, (markers, rows))
    let result :=
      (physicalTypeBudgetedSearchProgram C d default
        operation
        (fun source => originalMarginalPrefixArity P L
          source.val.val.1)
        (fun source pre => OriginalMarginalRowSupported P L
          source.val.val.1 pre)
        (fun source pre => suppliedRayClassLabel P
          (prodBitEncoding (checkedRawCSPBitEncoding L)
            natBitEncoding)
          (originalMarginalCoordinateRowProgram P L scalar)
          default source.val pre)
        (originalMarginalRayLabelOracleAt P L scalar default)
        reset).run initial
    (originalMarginalFreshTypeCacheProgramAt P L scalar
      default operation reset).run
        (source, (markers, rows)) = result.2.2.1.2 := by
  rfl

/-- The fixed-table physical cache search consumes exactly the
numeric Type Partition premise at its active split. -/
theorem originalMarginalFreshTypeCacheProgram_at_valid_of_partition
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (reset : PhysicalTypeSearchFullState
      (ExactOriginalRaySource P L scalar) d)
    (source : ExactOriginalRaySource P L scalar)
    (hpreserves : PreservesRelation operation
      (OriginalMarginalRowSupported P L
        source.val.val.1))
    (hpartition : IsPrefixTypePartition
      (OriginalMarginalRowSupported P L source.val.val.1)
      (suppliedRayClassLabel P
        (prodBitEncoding (checkedRawCSPBitEncoding L)
          natBitEncoding)
        (originalMarginalCoordinateRowProgram P L scalar)
        default source.val))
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
      (fun tuple => List.ofFn tuple ∈ rows)) :
    let cache :=
      (originalMarginalFreshTypeCacheProgramAt P L scalar
        default operation reset).run
          (source, (markers, rows))
    let support := OriginalMarginalRowSupported P L
      source.val.val.1
    let label := suppliedRayClassLabel P
      (prodBitEncoding (checkedRawCSPBitEncoding L)
        natBitEncoding)
      (originalMarginalCoordinateRowProgram P L scalar)
      default source.val
    IsFaithfulPhysicalTypeCache support label cache ∧
      IsSuccessorClosedTypeList support label
        (physicalKnownTypes cache) ∧
      physicalKnownTypes cache
        ⟨0, Nat.zero_lt_succ
          (originalMarginalPrefixArity P L
            source.val.val.1)⟩ =
        levelTypes support label 0 := by
  let C := exactOriginalRaySourceEncoding P L scalar
  let arity := fun source : ExactOriginalRaySource P L scalar =>
    originalMarginalPrefixArity P L source.val.val.1
  let support :=
    fun source : ExactOriginalRaySource P L scalar =>
      OriginalMarginalRowSupported P L source.val.val.1
  let label : (source : ExactOriginalRaySource P L scalar) →
      (Fin (arity source) → Fin d) → Fin d :=
    fun source pre => suppliedRayClassLabel P
      (prodBitEncoding (checkedRawCSPBitEncoding L)
        natBitEncoding)
      (originalMarginalCoordinateRowProgram P L scalar)
      default source.val pre
  let oracle := originalMarginalRayLabelOracleAt P L
    scalar default
  let initial := (physicalTypeInitialStateProgram C d).run
    (source, (markers, rows))
  let result :=
    (physicalTypeBudgetedSearchProgram C d default
      operation arity support label oracle reset).run
        initial
  have hfaithful : IsFaithfulPhysicalTypeCache
      (support source) (label source)
      result.2.2.1.2 :=
    physicalTypeBudgetedSearchProgram_initial_cache_faithful
      C d default operation hmalTsev arity
      support label oracle reset source hpreserves
      hpartition markers hlen rows hrows hframe
  have hlevels : ∀ level : Fin (arity source + 1),
      physicalKnownTypes result.2.2.1.2 level =
        levelTypes (support source) (label source)
          level.val :=
    physicalTypeBudgetedSearchProgram_initial_cache_complete
      C d default operation hmalTsev arity
      support label oracle reset source hpreserves
      hpartition markers hlen rows hrows hframe
  dsimp only
  rw [originalMarginalFreshTypeCacheProgram_at_run]
  refine ⟨hfaithful, ?_, hlevels
    ⟨0, Nat.zero_lt_succ (arity source)⟩⟩
  intro level parent _ child hchild _
  rw [hlevels level.succ]
  exact hchild

/-- The fresh cache is faithful, successor-closed, and root-complete.
The support frame remains a physical input to the controller. -/
theorem originalMarginalFreshTypeCacheProgram_at_valid
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (certificate : FiniteTypeStructuralCertificate P L)
    (scalar : Program
      (OriginalMarginalRowContext P L × Fin d) P.K
      (prodBitEncoding
        (originalMarginalRowContextEncoding P L)
        (finBitEncoding d)) P.bitEncoding)
    (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (reset : PhysicalTypeSearchFullState
      (ExactOriginalRaySource P L scalar) d)
    (source : ExactOriginalRaySource P L scalar)
    (hpreserves : PreservesRelation operation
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
      (fun tuple => List.ofFn tuple ∈ rows)) :
    let cache :=
      (originalMarginalFreshTypeCacheProgramAt P L scalar
        default operation reset).run
          (source, (markers, rows))
    let support := OriginalMarginalRowSupported P L
      source.val.val.1
    let label := suppliedRayClassLabel P
      (prodBitEncoding (checkedRawCSPBitEncoding L)
        natBitEncoding)
      (originalMarginalCoordinateRowProgram P L scalar)
      default source.val
    IsFaithfulPhysicalTypeCache support label cache ∧
      IsSuccessorClosedTypeList support label
        (physicalKnownTypes cache) ∧
      physicalKnownTypes cache
        ⟨0, Nat.zero_lt_succ
          (originalMarginalPrefixArity P L
            source.val.val.1)⟩ =
        levelTypes support label 0 := by
  exact originalMarginalFreshTypeCacheProgram_at_valid_of_partition
    P L scalar default operation hmalTsev reset source
    hpreserves
    (originalMarginalSuppliedRayLabel_typePartition_at
      P L certificate scalar default source.val
      source.property.1 source.property.2)
    markers hlen rows hrows hframe

end SymPlGH.Problem.CaiChen
