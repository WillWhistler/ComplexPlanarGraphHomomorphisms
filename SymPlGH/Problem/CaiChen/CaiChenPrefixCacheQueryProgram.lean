module

public import SymPlGH.Problem.CaiChen.CaiChenLabelCacheQueryProgram

/-!
# A source-paid prefix extension and cached row-class query

The physical input contains a public context, supplied Mal'tsev
frame, prefix, and cache. First select an optional complete row
extending that prefix. Then run the supplied costed label oracle and
the source-paid cache scanner on the selected row. Both optional
results are printed: an unsupported prefix is explicitly visible as
`none` in the first component, so the second component cannot be
misread as a successful query in that case.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Complexity.Structured
open SymPlGH.Complexity
open SymPlGH.Core

abbrev Row_caiChenPrefixCacheQueryProgram (d : ℕ) :=
  listBitEncoding (finBitEncoding d)
abbrev Rows_caiChenPrefixCacheQueryProgram (d : ℕ) :=
  listBitEncoding (Row_caiChenPrefixCacheQueryProgram d)
abbrev Markers_caiChenPrefixCacheQueryProgram :=
  listBitEncoding unitBitEncoding
abbrev State_caiChenPrefixCacheQueryProgram (d : ℕ) :=
  prodBitEncoding Markers_caiChenPrefixCacheQueryProgram (Rows_caiChenPrefixCacheQueryProgram d)
abbrev CaiChenPrefixCacheQueryProgram.Request (d : ℕ) :=
  prodBitEncoding (State_caiChenPrefixCacheQueryProgram d) (Row_caiChenPrefixCacheQueryProgram d)
open CaiChenPrefixCacheQueryProgram
abbrev Input_caiChenPrefixCacheQueryProgram {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding
    (prodBitEncoding contextEncoding (Request d))
    (Rows_caiChenPrefixCacheQueryProgram d)
abbrev CaiChenPrefixCacheQueryProgram.Result (d : ℕ) :=
  prodBitEncoding
    (optionBitEncoding (Row_caiChenPrefixCacheQueryProgram d))
    (optionBitEncoding (Row_caiChenPrefixCacheQueryProgram d))

/-- Source-paid query for a complete prefix extension and a known
type containing its row-class label. The output keeps the optional
extension separate from the optional cache hit. -/
noncomputable def prefixCacheQueryProgram
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label) :
    Program
      ((Context ×
          ((List Unit × List (List (Fin d))) ×
            List (Fin d))) ×
        List (List (Fin d)))
      (Option (List (Fin d)) ×
        Option (List (Fin d)))
      (Input_caiChenPrefixCacheQueryProgram contextEncoding d) (Result d) := by
  let In := Input_caiChenPrefixCacheQueryProgram contextEncoding d
  let contextRequest : Program _
      (Context ×
        ((List Unit × List (List (Fin d))) ×
          List (Fin d)))
      In
      (prodBitEncoding contextEncoding
        (Request d)) :=
    projectFirst
      (prodBitEncoding contextEncoding
        (Request d)) (Rows_caiChenPrefixCacheQueryProgram d)
  let known : Program _
      (List (List (Fin d))) In (Rows_caiChenPrefixCacheQueryProgram d) :=
    projectSecond
      (prodBitEncoding contextEncoding
        (Request d)) (Rows_caiChenPrefixCacheQueryProgram d)
  let context : Program _ Context In
      contextEncoding :=
    (projectFirst contextEncoding
      (Request d)).comp contextRequest
  let request : Program _
      ((List Unit × List (List (Fin d))) ×
        List (Fin d))
      In (Request d) :=
    (projectSecond contextEncoding
      (Request d)).comp contextRequest
  let extension : Program _
      (Option (List (Fin d))) In
      (optionBitEncoding (Row_caiChenPrefixCacheQueryProgram d)) :=
    (prefixExtensionProgram d default
      operation).comp request
  let physicalRow : Program _
      (List (Fin d)) In (Row_caiChenPrefixCacheQueryProgram d) :=
    (optionGetD (Row_caiChenPrefixCacheQueryProgram d) []).comp extension
  let queryInput : Program _
      ((Context × List (Fin d)) ×
        List (List (Fin d)))
      In
      (prodBitEncoding
        (prodBitEncoding contextEncoding (Row_caiChenPrefixCacheQueryProgram d))
        (Rows_caiChenPrefixCacheQueryProgram d)) :=
    (context.fanout physicalRow).fanout known
  let cached : Program _
      (Option (List (Fin d))) In
      (optionBitEncoding (Row_caiChenPrefixCacheQueryProgram d)) :=
    (labelCacheQueryProgram contextEncoding d
      default arity support label oracle).comp
        queryInput
  exact extension.fanout cached

/-- The prefix cache query program answers a cached prefix query. -/
@[simp] theorem prefixCacheQueryProgram_run
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (context : Context)
    (markers : List Unit)
    (rows : List (List (Fin d)))
    (pre : List (Fin d))
    (known : List (List (Fin d))) :
    (prefixCacheQueryProgram contextEncoding d
      default operation arity support label oracle).run
        ((context, ((markers, rows), pre)), known) =
      let extension :=
        (prefixExtensionProgram d default
          operation).run ((markers, rows), pre)
      (extension,
        (labelCacheQueryProgram contextEncoding d
          default arity support label oracle).run
            ((context, extension.getD []),
              known)) := by
  simp [prefixCacheQueryProgram]

/-- On a supported prefix, the compound machine selects an actual
supported complete row and then queries the cache at exactly that
row's semantic class. No equality to a particular supplied witness
is needed: the frame chooses a physical representative. -/
theorem prefixCacheQueryProgram_supported
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (context : Context)
    (hpreserves : SymPlGH.PreservesRelation
      operation (support context))
    (markers : List Unit)
    (hlen : markers.length = arity context)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows,
      row.length = arity context)
    (hframe : MalTsevFrame (support context)
      (fun tuple => List.ofFn tuple ∈ rows))
    (pre : List (Fin d))
    (target : Fin (arity context) → Fin d)
    (hsupported : support context target)
    (hpre : (List.ofFn target).take
      pre.length = pre)
    (known : List (List (Fin d))) :
    ∃ row : List (Fin d),
      (prefixCacheQueryProgram contextEncoding d
        default operation arity support label
          oracle).run
            ((context, ((markers, rows), pre)),
              known) =
        (some row,
          (firstCachedTypeProgram d).run
            (label context
              (malTsevRowTuple default
                (arity context) row), known)) ∧
      row.length = arity context ∧
      support context
        (malTsevRowTuple default
          (arity context) row) ∧
      row.take pre.length = pre := by
  obtain ⟨row, hrow⟩ :=
    prefixExtensionProgram_complete default
      operation hmalTsev (support context)
      hpreserves markers hlen rows hrows
      hframe pre target hsupported hpre
  obtain ⟨hrowLength, hrelation,
      hprefix⟩ :=
    prefixExtensionProgram_sound default
      operation hmalTsev (support context)
      hpreserves markers hlen rows hrows
      hframe pre target hpre row hrow
  have hprinted : List.ofFn
      (malTsevRowTuple default
        (arity context) row) = row :=
    malTsevRowTuple_ofFn default row hrowLength
  have hquery :
      (labelCacheQueryProgram contextEncoding d
        default arity support label oracle).run
          ((context, row), known) =
      (firstCachedTypeProgram d).run
        (label context
          (malTsevRowTuple default
            (arity context) row), known) := by
    simpa only [hprinted] using
      labelCacheQueryProgram_supported
        contextEncoding d default arity support
        label oracle context
        (malTsevRowTuple default
          (arity context) row) hrelation known
  refine ⟨row, ?_, hrowLength,
    hrelation, hprefix⟩
  simp only [prefixCacheQueryProgram_run,
    hrow, Option.getD_some, hquery]

/-- Under Type Partition, a cache miss means every faithful stored
type is disjoint from the queried supported prefix type. This is the
invariant needed before spending a new type-cache record in the
recursive miss branch. -/
theorem prefixCacheQueryProgram_miss_disjoint
    {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : SymPlGH.IsMalTsev operation)
    (arity : Context → ℕ)
    (support : (context : Context) →
      (Fin (arity context) → Fin d) → Prop)
    (label : (context : Context) →
      (Fin (arity context) → Fin d) → Fin d)
    (oracle : CostedClassLabelOracle
      Context contextEncoding d arity support label)
    (context : Context)
    (hpreserves : SymPlGH.PreservesRelation
      operation (support context))
    (hpartition : IsPrefixTypePartition
      (support context) (label context))
    (markers : List Unit)
    (hlen : markers.length = arity context)
    (rows : List (List (Fin d)))
    (hrows : ∀ row ∈ rows,
      row.length = arity context)
    (hframe : MalTsevFrame (support context)
      (fun tuple => List.ofFn tuple ∈ rows))
    (pre : List (Fin d))
    (target : Fin (arity context) → Fin d)
    (hsupported : support context target)
    (hpre : (List.ofFn target).take
      pre.length = pre)
    (known : List (List (Fin d)))
    (hfaithful : ∀ cached ∈ known,
      ∃ cachedPre : List (Fin d),
        cachedPre.length = pre.length ∧
          cached.toFinset = prefixType
            (support context) (label context)
              cachedPre)
    (hmiss :
      ((prefixCacheQueryProgram contextEncoding d
        default operation arity support label
          oracle).run
            ((context, ((markers, rows), pre)),
              known)).2 = none)
    (cached : List (Fin d))
    (hknown : cached ∈ known) :
    Disjoint cached.toFinset
      (prefixType (support context)
        (label context) pre) := by
  classical
  obtain ⟨row, hquery, hrowLength,
      hrelation, hrowPrefix⟩ :=
    prefixCacheQueryProgram_supported
      contextEncoding d default operation
      hmalTsev arity support label oracle
      context hpreserves markers hlen rows
      hrows hframe pre target hsupported
      hpre known
  let tuple := malTsevRowTuple default
    (arity context) row
  have hprinted : List.ofFn tuple = row :=
    malTsevRowTuple_ofFn default row hrowLength
  have htuplePrefix :
      (List.ofFn tuple).take pre.length =
        pre := by
    rw [hprinted]
    exact hrowPrefix
  have hcache :
      (firstCachedTypeProgram d).run
        (label context tuple, known) = none := by
    exact (congrArg Prod.snd hquery).symm.trans
      hmiss
  obtain ⟨cachedPre, hcachedLength,
      hcachedType⟩ :=
    hfaithful cached hknown
  apply Finset.disjoint_left.mpr
  intro classId hclassCached hclassTarget
  have hclassStored : classId ∈
      prefixType (support context)
        (label context) cachedPre := by
    rw [← hcachedType]
    exact hclassCached
  have hsame := prefixType_eq_of_shared_label
    (support context) (label context)
    hpartition pre cachedPre hcachedLength.symm
    classId hclassTarget hclassStored
  have hown : label context tuple ∈
      prefixType (support context)
        (label context) pre :=
    label_mem_prefixType (support context)
      (label context) pre tuple hrelation
      htuplePrefix
  have hlabelStored : label context tuple ∈
      cached := by
    have hmem : label context tuple ∈
        cached.toFinset := by
      rw [hcachedType, ← hsame]
      exact hown
    simpa only [List.mem_toFinset] using hmem
  have hsome :=
    (firstCachedTypeProgram_isSome_iff d
      (label context tuple) known).2
        ⟨cached, hknown, hlabelStored⟩
  rw [hcache] at hsome
  simp at hsome

end SymPlGH.Problem.CaiChen
