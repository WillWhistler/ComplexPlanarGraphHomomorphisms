module

public import SymPlGH.Problem.CaiChen.CaiChenTerminalTypeRowProgram

/-!
# One source-paid terminal type-cache miss update

For a supported complete prefix, the class type is a singleton. The
program selects one physical full row from the source frame, prints
its singleton type through the supplied costed label oracle, and
inserts that type at the full-length cache level. The theorem below
requires a genuine cache miss and proves the outer cache stays
faithful with one more row.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen


open SymPlGH
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity
open SymPlGH.Core

abbrev F_caiChenPhysicalTerminalUpdateProgram (d : ℕ) := finBitEncoding d
abbrev Row_caiChenPhysicalTerminalUpdateProgram (d : ℕ) :=
  listBitEncoding (F_caiChenPhysicalTerminalUpdateProgram d)
abbrev Rows_caiChenPhysicalTerminalUpdateProgram (d : ℕ) :=
  listBitEncoding (Row_caiChenPhysicalTerminalUpdateProgram d)
abbrev CaiChenPhysicalTerminalUpdateProgram.Cache (d : ℕ) :=
  listBitEncoding (Rows_caiChenPhysicalTerminalUpdateProgram d)
open CaiChenPhysicalTerminalUpdateProgram
abbrev Markers_caiChenPhysicalTerminalUpdateProgram :=
  listBitEncoding unitBitEncoding
abbrev State_caiChenPhysicalTerminalUpdateProgram (d : ℕ) :=
  prodBitEncoding Markers_caiChenPhysicalTerminalUpdateProgram (Rows_caiChenPhysicalTerminalUpdateProgram d)
abbrev CaiChenPhysicalTerminalUpdateProgram.Request (d : ℕ) :=
  prodBitEncoding (State_caiChenPhysicalTerminalUpdateProgram d) (Row_caiChenPhysicalTerminalUpdateProgram d)
abbrev Input_caiChenPhysicalTerminalUpdateProgram {Context : Type}
    (contextEncoding : BitEncoding Context)
    (d : ℕ) :=
  prodBitEncoding
    (prodBitEncoding contextEncoding (Request d))
    (Cache d)
abbrev CaiChenPhysicalTerminalUpdateProgram.Result (d : ℕ) :=
  prodBitEncoding
    (optionBitEncoding (Row_caiChenPhysicalTerminalUpdateProgram d)) (Row_caiChenPhysicalTerminalUpdateProgram d)
abbrev Output_caiChenPhysicalTerminalUpdateProgram (d : ℕ) :=
  prodBitEncoding (Result d) (Cache d)

/-- The terminal miss client. It remains total on malformed or
unsupported physical inputs; its theorem applies only to a supported
full-length prefix and a faithful cache miss. -/
noncomputable def physicalTerminalUpdateProgram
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
      ((Option (List (Fin d)) ×
          List (Fin d)) ×
        List (List (List (Fin d))))
      (Input_caiChenPhysicalTerminalUpdateProgram contextEncoding d) (Output_caiChenPhysicalTerminalUpdateProgram d) := by
  let In := Input_caiChenPhysicalTerminalUpdateProgram contextEncoding d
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
      In (Row_caiChenPhysicalTerminalUpdateProgram d) :=
    (projectSecond (State_caiChenPhysicalTerminalUpdateProgram d) (Row_caiChenPhysicalTerminalUpdateProgram d)).comp
      request
  let cache : Program _
      (List (List (List (Fin d))))
      In (Cache d) :=
    projectSecond
      (prodBitEncoding contextEncoding
        (Request d)) (Cache d)
  let length : Program _ ℕ In
      natBitEncoding :=
    (lengthFramedList (F_caiChenPhysicalTerminalUpdateProgram d)).comp pre
  let extension : Program _
      (Option (List (Fin d))) In
      (optionBitEncoding (Row_caiChenPhysicalTerminalUpdateProgram d)) :=
    (prefixExtensionProgram d default
      operation).comp request
  let physicalRow : Program _
      (List (Fin d)) In (Row_caiChenPhysicalTerminalUpdateProgram d) :=
    (optionGetD (Row_caiChenPhysicalTerminalUpdateProgram d) []).comp extension
  let typeRow : Program _
      (List (Fin d)) In (Row_caiChenPhysicalTerminalUpdateProgram d) :=
    (terminalTypeRowProgram
      contextEncoding d default arity support
        label oracle).comp
          (context.fanout physicalRow)
  let updated : Program _
      (List (List (List (Fin d))))
      In (Cache d) :=
    (insertPhysicalTypeProgram d).comp
      ((length.fanout typeRow).fanout cache)
  exact (extension.fanout typeRow).fanout
    updated

/-- The terminal update program inserts the terminal type of a supported complete prefix into the
    cache. -/
@[simp] theorem physicalTerminalUpdateProgram_run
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
    (physicalTerminalUpdateProgram
      contextEncoding d default operation
      arity support label oracle).run
        ((context, ((markers, rows), pre)),
          cache) =
      let extension :=
        (prefixExtensionProgram d default
          operation).run
            ((markers, rows), pre)
      let typeRow :=
        (terminalTypeRowProgram
          contextEncoding d default arity
            support label oracle).run
              (context, extension.getD [])
      ((extension, typeRow),
        (insertPhysicalTypeProgram d).run
          ((pre.length, typeRow), cache)) := by
  simp [physicalTerminalUpdateProgram]

/-- A supported full-length cache miss inserts one singleton type
row, preserves the full aligned physical cache invariant, and raises
the stored row count by exactly one. -/
theorem physicalTerminalUpdateProgram_exact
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
    (hpreLength : pre.length = arity context)
    (target : Fin (arity context) → Fin d)
    (hsupported : support context target)
    (hpre : (List.ofFn target).take
      pre.length = pre)
    (cache : List (List (List (Fin d))))
    (hcache : IsFaithfulPhysicalTypeCache
      (support context) (label context) cache)
    (hmiss :
      ((prefixCacheQueryProgram contextEncoding d
        default operation arity support label
          oracle).run
            ((context, ((markers, rows), pre)),
              cache[pre.length]?.getD [])).2 =
                none) :
    ∃ fullRow typeRow : List (Fin d),
      ∃ updatedCache :
        List (List (List (Fin d))),
      (physicalTerminalUpdateProgram
        contextEncoding d default operation
        arity support label oracle).run
          ((context, ((markers, rows), pre)),
            cache) =
        ((some fullRow, typeRow), updatedCache) ∧
      fullRow = pre ∧
      typeRow.toFinset = prefixType
        (support context) (label context) pre ∧
      IsFaithfulPhysicalTypeCache
        (support context) (label context)
          updatedCache ∧
      updatedCache.flatten.length =
        cache.flatten.length + 1 := by
  let known := cache[pre.length]?.getD []
  have hindex : pre.length < cache.length := by
    rw [hcache.1, hpreLength]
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
  have hfullEq : fullRow = pre := by
    have htake : fullRow.take pre.length =
        fullRow := by
      rw [hpreLength, ← hrowLength]
      exact List.take_length
    exact htake.symm.trans hrowPrefix
  let tuple := malTsevRowTuple default
    (arity context) fullRow
  have hprinted : List.ofFn tuple =
      fullRow :=
    malTsevRowTuple_ofFn default fullRow
      hrowLength
  let typeRow :=
    (terminalTypeRowProgram
      contextEncoding d default arity support
        label oracle).run (context, fullRow)
  have htypeNodup : typeRow.Nodup := by
    have hterminal :=
      terminalTypeRowProgram_supported
        contextEncoding d default arity
        support label oracle context tuple
        hrelation
    rw [hprinted] at hterminal
    simp [typeRow, hterminal]
  have htypeExact : typeRow.toFinset =
      prefixType (support context)
        (label context) pre := by
    have hterminal :=
      terminalTypeRowProgram_exact
        contextEncoding d default arity
        support label oracle context tuple
        hrelation
    rw [hprinted] at hterminal
    exact hterminal.trans (by rw [hfullEq])
  have htypeNonempty :
      (prefixType (support context)
        (label context) pre).Nonempty :=
    ⟨label context target,
      label_mem_prefixType (support context)
        (label context) pre target
        hsupported hpre⟩
  have htypeLevel : typeRow.toFinset ∈
      levelTypes (support context)
        (label context) pre.length := by
    rw [htypeExact]
    exact prefixType_mem_levelTypes
      (support context) (label context)
      pre htypeNonempty
  have hnew : ∀ cached ∈ known,
      Disjoint typeRow.toFinset
        cached.toFinset := by
    intro cached hcached
    have hdisjoint :=
      prefixCacheQueryProgram_miss_disjoint
        contextEncoding d default operation
        hmalTsev arity support label oracle
        context hpreserves hpartition markers
        hlen rows hrows hframe pre target
        hsupported hpre known hfaithful hmiss
        cached hcached
    rw [htypeExact]
    exact hdisjoint.symm
  let updatedCache :=
    (insertPhysicalTypeProgram d).run
      ((pre.length, typeRow), cache)
  have hpreserved : IsFaithfulPhysicalTypeCache
      (support context) (label context)
        updatedCache :=
    insertPhysicalTypeProgram_preserves
      (support context) (label context)
      cache hcache pre.length hindex
      typeRow htypeNodup htypeLevel hnew
  have hcount : updatedCache.flatten.length =
      cache.flatten.length + 1 :=
    insertPhysicalTypeProgram_total_rows_succ
      d pre.length typeRow cache hindex
  refine ⟨fullRow, typeRow, updatedCache,
    ?_, hfullEq, htypeExact,
    hpreserved, hcount⟩
  simp only [physicalTerminalUpdateProgram_run,
    hfullRow, Option.getD_some, typeRow,
    updatedCache]

end SymPlGH.Problem.CaiChen
