module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackBounds

/-!
# Source-paid query of a completed Cai–Chen type cache

A supported physical prefix need not come with a complete tuple. The
program first selects one full extension from the supplied Mal'tsev
frame, then queries the completed physical type table with the
supplied costed label program. Both optional outputs remain visible.
The table's root completeness and successor closure are explicit
semantic hypotheses, supplied by the recursive table builder.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity
open SymPlGH.Core

abbrev F_caiChenCompletedPrefixQueryProgram (d : ℕ) := finBitEncoding d
abbrev Row_caiChenCompletedPrefixQueryProgram (d : ℕ) :=
  listBitEncoding (F_caiChenCompletedPrefixQueryProgram d)
abbrev Rows_caiChenCompletedPrefixQueryProgram (d : ℕ) :=
  listBitEncoding (Row_caiChenCompletedPrefixQueryProgram d)
abbrev CaiChenCompletedPrefixQueryProgram.Cache (d : ℕ) :=
  listBitEncoding (Rows_caiChenCompletedPrefixQueryProgram d)
open CaiChenCompletedPrefixQueryProgram
abbrev Markers_caiChenCompletedPrefixQueryProgram :=
  listBitEncoding unitBitEncoding
abbrev State_caiChenCompletedPrefixQueryProgram (d : ℕ) :=
  prodBitEncoding Markers_caiChenCompletedPrefixQueryProgram (Rows_caiChenCompletedPrefixQueryProgram d)
abbrev CaiChenCompletedPrefixQueryProgram.Request (d : ℕ) :=
  prodBitEncoding (State_caiChenCompletedPrefixQueryProgram d) (Row_caiChenCompletedPrefixQueryProgram d)
abbrev Input_caiChenCompletedPrefixQueryProgram {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding
    (prodBitEncoding contextEncoding (Request d))
    (Cache d)
abbrev Output_caiChenCompletedPrefixQueryProgram (d : ℕ) :=
  prodBitEncoding
    (optionBitEncoding (Row_caiChenCompletedPrefixQueryProgram d))
    (optionBitEncoding (Row_caiChenCompletedPrefixQueryProgram d))

/-- Return a physical complete extension and its cached exact type
row when possible. All scans run on encoded frame, prefix and cache
lists, and the class-label program is supplied with its own TM2 cost. -/
noncomputable def completedPrefixTypeQueryProgram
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
        List (List (List (Fin d))))
      (Option (List (Fin d)) ×
        Option (List (Fin d)))
      (Input_caiChenCompletedPrefixQueryProgram contextEncoding d) (Output_caiChenCompletedPrefixQueryProgram d) := by
  let In := Input_caiChenCompletedPrefixQueryProgram contextEncoding d
  let contextRequest : Program _
      (Context ×
        ((List Unit × List (List (Fin d))) ×
          List (Fin d)))
      In
      (prodBitEncoding contextEncoding
        (Request d)) :=
    projectFirst
      (prodBitEncoding contextEncoding
        (Request d)) (Cache d)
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
  let pre : Program _ (List (Fin d))
      In (Row_caiChenCompletedPrefixQueryProgram d) :=
    (projectSecond (State_caiChenCompletedPrefixQueryProgram d) (Row_caiChenCompletedPrefixQueryProgram d)).comp
      request
  let cache : Program _
      (List (List (List (Fin d))))
      In (Cache d) :=
    projectSecond
      (prodBitEncoding contextEncoding
        (Request d)) (Cache d)
  let extension : Program _
      (Option (List (Fin d))) In
      (optionBitEncoding (Row_caiChenCompletedPrefixQueryProgram d)) :=
    (prefixExtensionProgram d default
      operation).comp request
  let physicalRow : Program _
      (List (Fin d)) In (Row_caiChenCompletedPrefixQueryProgram d) :=
    (optionGetD (Row_caiChenCompletedPrefixQueryProgram d) []).comp extension
  let tableInput : Program _
      ((Context × List (Fin d)) ×
        (List (Fin d) ×
          List (List (List (Fin d)))))
      In
      (prodBitEncoding
        (prodBitEncoding contextEncoding (Row_caiChenCompletedPrefixQueryProgram d))
        (prodBitEncoding (Row_caiChenCompletedPrefixQueryProgram d) (Cache d))) :=
    (context.fanout physicalRow).fanout
      (pre.fanout cache)
  let typeRow : Program _
      (Option (List (Fin d))) In
      (optionBitEncoding (Row_caiChenCompletedPrefixQueryProgram d)) :=
    (physicalTypeTableQueryProgram
      contextEncoding d default arity support
        label oracle).comp tableInput
  exact extension.fanout typeRow

/-- The prefix type query program answers a prefix type query. -/
@[simp] theorem completedPrefixTypeQueryProgram_run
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
    (cache : List (List (List (Fin d)))) :
    (completedPrefixTypeQueryProgram
      contextEncoding d default operation
      arity support label oracle).run
        ((context, ((markers, rows), pre)),
          cache) =
      let extension :=
        (prefixExtensionProgram d default
          operation).run
            ((markers, rows), pre)
      (extension,
        (physicalTypeTableQueryProgram
          contextEncoding d default arity support
            label oracle).run
              ((context, extension.getD []),
                (pre, cache))) := by
  simp [completedPrefixTypeQueryProgram]

/-- A supported prefix in a completed faithful cache yields both an
actual full row and the exact prefix type row. The physical extension
and table scan are each paid by their encoded inputs. -/
theorem completedPrefixTypeQueryProgram_exact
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
    (cache : List (List (List (Fin d))))
    (hcache : IsFaithfulPhysicalTypeCache
      (support context) (label context) cache)
    (hclosed : IsSuccessorClosedTypeList
      (support context) (label context)
        (physicalKnownTypes cache))
    (hroot :
      physicalKnownTypes cache
        ⟨0, Nat.zero_lt_succ
          (arity context)⟩ =
        levelTypes (support context)
          (label context) 0)
    (pre : List (Fin d))
    (target : Fin (arity context) → Fin d)
    (hsupported : support context target)
    (hpre : (List.ofFn target).take
      pre.length = pre) :
    ∃ fullRow typeRow : List (Fin d),
      (completedPrefixTypeQueryProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context, ((markers, rows), pre)),
            cache) =
        (some fullRow, some typeRow) ∧
      fullRow.length = arity context ∧
      support context
        (malTsevRowTuple default
          (arity context) fullRow) ∧
      fullRow.take pre.length = pre ∧
      typeRow.toFinset = prefixType
        (support context) (label context)
          pre := by
  obtain ⟨fullRow, hfullRow⟩ :=
    prefixExtensionProgram_complete default
      operation hmalTsev (support context)
      hpreserves markers hlen rows hrows
      hframe pre target hsupported hpre
  obtain ⟨hrowLength, hrelation,
      hrowPrefix⟩ :=
    prefixExtensionProgram_sound default
      operation hmalTsev (support context)
      hpreserves markers hlen rows hrows
      hframe pre target hpre fullRow hfullRow
  let tuple := malTsevRowTuple default
    (arity context) fullRow
  have hprinted : List.ofFn tuple =
      fullRow :=
    malTsevRowTuple_ofFn default fullRow
      hrowLength
  have htyped : pre.length ≤ arity context := by
    have hlen' := congrArg List.length hpre
    simp at hlen'
    omega
  have htuplePrefix :
      (List.ofFn tuple).take pre.length =
        pre := by
    rw [hprinted]
    exact hrowPrefix
  obtain ⟨typeRow, htypeRow,
      htypeExact⟩ :=
    physicalTypeTableQueryProgram_exact
      contextEncoding d default arity support
      label oracle context hpartition cache
      hcache hclosed hroot pre htyped tuple
      hrelation htuplePrefix
  have htypeRowPhysical :
      (physicalTypeTableQueryProgram
        contextEncoding d default arity support
          label oracle).run
            ((context, fullRow),
              (pre, cache)) =
        some typeRow := by
    simpa only [hprinted] using htypeRow
  refine ⟨fullRow, typeRow, ?_,
    hrowLength, hrelation, hrowPrefix,
    htypeExact⟩
  simp only [completedPrefixTypeQueryProgram_run,
    hfullRow, Option.getD_some,
    htypeRowPhysical]

/-- A hit in a merely faithful partial cache already identifies the
exact type of the queried supported prefix. Root completeness and
successor closure are unnecessary for this hit branch. -/
theorem partialPrefixTypeQueryProgram_hit_exact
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
    (cache : List (List (List (Fin d))))
    (hcache : IsFaithfulPhysicalTypeCache
      (support context) (label context) cache)
    (pre : List (Fin d))
    (typedTarget : Fin (arity context) → Fin d)
    (htyped : (List.ofFn typedTarget).take
      pre.length = pre)
    (fullRow typeRow : List (Fin d))
    (hresult :
      (completedPrefixTypeQueryProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context, ((markers, rows), pre)),
            cache) =
        (some fullRow, some typeRow)) :
    fullRow.length = arity context ∧
      support context
        (malTsevRowTuple default
          (arity context) fullRow) ∧
      fullRow.take pre.length = pre ∧
      typeRow.toFinset = prefixType
        (support context) (label context)
          pre := by
  let known := cache[pre.length]?.getD []
  have hpreLength : pre.length ≤
      arity context := by
    have hlen' := congrArg List.length htyped
    simp at hlen'
    omega
  have hlevel : IsFaithfulPhysicalTypeRows
      (support context) (label context)
        pre.length known := by
    let level : Fin (arity context + 1) :=
      ⟨pre.length, by omega⟩
    simpa only [known, level] using
      hcache.2 level
  have hfaithful : ∀ cached ∈ known,
      ∃ cachedPre : List (Fin d),
        cachedPre.length = pre.length ∧
          cached.toFinset = prefixType
            (support context) (label context)
              cachedPre := by
    intro cached hcached
    exact levelTypes_member_has_prefix
      (support context) (label context)
      pre.length cached.toFinset
      (hlevel.2 cached hcached).2
  have hfull :
      (prefixExtensionProgram d default
        operation).run
          ((markers, rows), pre) =
        some fullRow := by
    have hfirst := congrArg Prod.fst hresult
    simpa only [completedPrefixTypeQueryProgram_run]
      using hfirst
  obtain ⟨hrowLength, hrelation,
      hrowPrefix⟩ :=
    prefixExtensionProgram_sound default
      operation hmalTsev (support context)
      hpreserves markers hlen rows hrows
      hframe pre typedTarget htyped
      fullRow hfull
  let tuple := malTsevRowTuple default
    (arity context) fullRow
  have hprinted : List.ofFn tuple =
      fullRow :=
    malTsevRowTuple_ofFn default fullRow
      hrowLength
  have htuplePrefix :
      (List.ofFn tuple).take pre.length =
        pre := by
    rw [hprinted]
    exact hrowPrefix
  have htype :
      (physicalTypeTableQueryProgram
        contextEncoding d default arity support
          label oracle).run
            ((context, fullRow),
              (pre, cache)) =
        some typeRow := by
    have hsecond := congrArg Prod.snd hresult
    simpa only [completedPrefixTypeQueryProgram_run,
      hfull, Option.getD_some]
        using hsecond
  rw [physicalTypeTableQueryProgram_run]
    at htype
  have htype' :
      (labelCacheQueryProgram
        contextEncoding d default arity support
          label oracle).run
            ((context, List.ofFn tuple),
              known) = some typeRow := by
    simpa only [hprinted, known] using htype
  have htypeExact :=
    labelCacheQueryProgram_hit_exact
      contextEncoding d default arity support
      label oracle context hpartition pre
      tuple hrelation htuplePrefix known
      hfaithful typeRow htype'
  exact ⟨hrowLength, hrelation,
    hrowPrefix, htypeExact⟩

end SymPlGH.Problem.CaiChen
