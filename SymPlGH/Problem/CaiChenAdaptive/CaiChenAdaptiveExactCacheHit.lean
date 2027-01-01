module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptiveMarginalTypeQuery
public import SymPlGH.Problem.Nonplanar.NonplanarFiniteTypeClassPrefix
public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeCacheUpdate

/-!
# Exact adaptive cache hits

An adaptive cache may contain rows already proved complete, while
other levels or entries are absent. A stored complete row remains
complete when the weighted-ray registry grows. At a supported query,
one shared ray name identifies the same semantic type by Type
Partition. This validates a cache hit without treating a merely
sound partial row as complete.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Problem
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

abbrev F_caiChenAdaptiveExactCacheHit (d : ℕ) := finBitEncoding d
abbrev Row_caiChenAdaptiveExactCacheHit (d : ℕ) := listBitEncoding (F_caiChenAdaptiveExactCacheHit d)
abbrev Rows_caiChenAdaptiveExactCacheHit (d : ℕ) := listBitEncoding (Row_caiChenAdaptiveExactCacheHit d)
abbrev CaiChenAdaptiveExactCacheHit.Cache (d : ℕ) := listBitEncoding (Rows_caiChenAdaptiveExactCacheHit d)
open CaiChenAdaptiveExactCacheHit

/-- An append-only registry assigns one numeric name to each
projective ray already present in its rows. -/
theorem ActualMarginalRayRegistry.name_eq_of_ray
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (first second : Fin d)
    (hfirst : first.val < registry.rows.length)
    (hsecond : second.val < registry.rows.length)
    (hray :
      projectiveRay P.K
        (registry.rows[first.val]'hfirst) =
      projectiveRay P.K
        (registry.rows[second.val]'hsecond)) :
    first = second := by
  apply Fin.ext
  have hget :
      (registry.rows.map (projectiveRay P.K))[
        first.val]'(by simpa using hfirst) =
      (registry.rows.map (projectiveRay P.K))[
        second.val]'(by simpa using hsecond) := by
    simpa only [List.getElem_map] using hray
  exact (registry.nodupRays.getElem_inj_iff).mp hget

/-- A complete type row contains the registry name of every
supported full tuple extending its prefix. -/
theorem IsExactAdaptiveTypeRow.contains_name
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (pre names : List (Fin d))
    (hexact : IsExactAdaptiveTypeRow P f registry
      pre names)
    (tuple : Fin n → Fin d)
    (hnonzero : nonplanarRowVector f tuple ≠ 0)
    (hpre : (List.ofFn tuple).take pre.length = pre)
    (name : Fin d)
    (hindex : name.val < registry.rows.length)
    (hray :
      projectiveRay P.K (nonplanarRowVector f tuple) =
        projectiveRay P.K
          (registry.rows[name.val]'hindex)) :
    name ∈ names := by
  obtain ⟨other, hother, hotherIndex,
    hotherRay⟩ := hexact.2 tuple hnonzero hpre
  have hrayEq :
      projectiveRay P.K
        (registry.rows[name.val]'hindex) =
      projectiveRay P.K
        (registry.rows[other.val]'hotherIndex) :=
    hray.symm.trans hotherRay
  have hsame := registry.name_eq_of_ray P f
    name other hindex hotherIndex hrayEq
  simpa only [hsame] using hother

/-- A completed cached row transfers to a supported query prefix
when a witnessed query ray has one name in that row. This is the
semantic justification for skipping a recursive cache-hit branch. -/
theorem exactAdaptiveTypeRow_transfer_of_shared_ray_of_partition
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (hpartition : ∀ left right : List (Fin d),
      left.length = right.length →
        prefixStructuralClasses
          (fun row : Fin n → Fin d =>
            nonplanarRowVector f row ≠ 0)
          (nonplanarRowRayClass P f) left =
          prefixStructuralClasses
            (fun row : Fin n → Fin d =>
              nonplanarRowVector f row ≠ 0)
            (nonplanarRowRayClass P f) right ∨
        Disjoint
          (prefixStructuralClasses
            (fun row : Fin n → Fin d =>
              nonplanarRowVector f row ≠ 0)
            (nonplanarRowRayClass P f) left)
          (prefixStructuralClasses
            (fun row : Fin n → Fin d =>
              nonplanarRowVector f row ≠ 0)
            (nonplanarRowRayClass P f) right))
    (registry : ActualMarginalRayRegistry P f)
    (cachedPre queryPre : List (Fin d))
    (hlength : cachedPre.length = queryPre.length)
    (names : List (Fin d))
    (hexact : IsExactAdaptiveTypeRow P f registry
      cachedPre names)
    (name : Fin d) (hname : name ∈ names)
    (hindex : name.val < registry.rows.length)
    (tuple : Fin n → Fin d)
    (hnonzero : nonplanarRowVector f tuple ≠ 0)
    (hqueryPre : (List.ofFn tuple).take
      queryPre.length = queryPre)
    (hray :
      projectiveRay P.K (nonplanarRowVector f tuple) =
        projectiveRay P.K
          (registry.rows[name.val]'hindex)) :
    IsExactAdaptiveTypeRow P f registry
      queryPre names := by
  obtain ⟨cachedIndex, cachedTuple,
    hcachedNonzero, hcachedPre,
    hcachedRay⟩ := hexact.1 name hname
  have hsharedRay :
      nonplanarRowRayClass P f cachedTuple =
        nonplanarRowRayClass P f tuple := by
    apply Subtype.ext
    exact hcachedRay.trans hray.symm
  have hclasses :
      prefixStructuralClasses
          (fun row : Fin n → Fin d =>
            nonplanarRowVector f row ≠ 0)
          (nonplanarRowRayClass P f) cachedPre =
        prefixStructuralClasses
          (fun row : Fin n → Fin d =>
            nonplanarRowVector f row ≠ 0)
          (nonplanarRowRayClass P f) queryPre := by
    rcases hpartition cachedPre queryPre hlength with
      hequal | hdisjoint
    · exact hequal
    · have hleft :
          nonplanarRowRayClass P f cachedTuple ∈
            prefixStructuralClasses
              (fun row : Fin n → Fin d =>
                nonplanarRowVector f row ≠ 0)
              (nonplanarRowRayClass P f) cachedPre :=
        ⟨cachedTuple, hcachedNonzero,
          hcachedPre, rfl⟩
      have hright :
          nonplanarRowRayClass P f cachedTuple ∈
            prefixStructuralClasses
              (fun row : Fin n → Fin d =>
                nonplanarRowVector f row ≠ 0)
              (nonplanarRowRayClass P f) queryPre :=
        ⟨tuple, hnonzero, hqueryPre,
          hsharedRay.symm⟩
      exact False.elim
        ((Set.disjoint_left.mp hdisjoint)
          hleft hright)
  constructor
  · intro member hmember
    obtain ⟨hmemberIndex, sourceTuple,
      hsourceNonzero, hsourcePre,
      hsourceRay⟩ := hexact.1 member hmember
    have hclass :
        nonplanarRowRayClass P f sourceTuple ∈
          prefixStructuralClasses
            (fun row : Fin n → Fin d =>
              nonplanarRowVector f row ≠ 0)
            (nonplanarRowRayClass P f) queryPre := by
      rw [← hclasses]
      exact ⟨sourceTuple, hsourceNonzero,
        hsourcePre, rfl⟩
    obtain ⟨queryTuple, hqueryNonzero,
      hqueryPrefix, hclassEq⟩ := hclass
    refine ⟨hmemberIndex, queryTuple,
      hqueryNonzero, hqueryPrefix, ?_⟩
    exact (congrArg Subtype.val hclassEq).trans
      hsourceRay
  · intro queryTuple hqueryNonzero hqueryPrefix
    have hclass :
        nonplanarRowRayClass P f queryTuple ∈
          prefixStructuralClasses
            (fun row : Fin n → Fin d =>
              nonplanarRowVector f row ≠ 0)
            (nonplanarRowRayClass P f) cachedPre := by
      rw [hclasses]
      exact ⟨queryTuple, hqueryNonzero,
        hqueryPrefix, rfl⟩
    obtain ⟨sourceTuple, hsourceNonzero,
      hsourcePrefix, hclassEq⟩ := hclass
    obtain ⟨member, hmember, hmemberIndex,
      hmemberRay⟩ :=
      hexact.2 sourceTuple hsourceNonzero
        hsourcePrefix
    refine ⟨member, hmember, hmemberIndex, ?_⟩
    exact (congrArg Subtype.val hclassEq).symm.trans
      hmemberRay

/-- A cache level contains only complete weighted-ray rows at the
indicated prefix length. It may omit other types. Distinct rows have
distinct sets of names, so each completed type is stored once. -/
def IsExactAdaptiveTypeLevel
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (level : ℕ)
    (known : List (List (Fin d))) : Prop :=
  (known.map List.toFinset).Nodup ∧
    ∀ names ∈ known,
      ∃ pre : List (Fin d),
        pre.length = level ∧
        IsExactAdaptiveTypeRow P f registry
          pre names ∧
        names.Nodup ∧ names ≠ []

/-- Appending weighted rays preserves every completed cache entry:
old names remain stable, and completeness quantified over actual
rows before the extension. -/
theorem IsExactAdaptiveTypeLevel.of_registry_prefix
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (old newer : ActualMarginalRayRegistry P f)
    (hprefix : old.rows <+: newer.rows)
    (level : ℕ)
    (known : List (List (Fin d)))
    (hknown : IsExactAdaptiveTypeLevel P f old
      level known) :
    IsExactAdaptiveTypeLevel P f newer
      level known := by
  refine ⟨hknown.1, ?_⟩
  intro names hmember
  obtain ⟨pre, hlength, hexact, hnodup,
    hnonempty⟩ := hknown.2 names hmember
  exact ⟨pre, hlength,
    hexact.of_registry_prefix P f old newer
      hprefix pre names,
    hnodup, hnonempty⟩

/-- A source-paid lookup in a partial exact cache can skip recursion
on a hit. The queried name must be certified as the weighted ray of
one supported full tuple at the current registry. -/
theorem firstCachedTypeProgram_exact_adaptive_hit_of_partition
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (hpartition : ∀ left right : List (Fin d),
      left.length = right.length →
        prefixStructuralClasses
          (fun row : Fin n → Fin d =>
            nonplanarRowVector f row ≠ 0)
          (nonplanarRowRayClass P f) left =
          prefixStructuralClasses
            (fun row : Fin n → Fin d =>
              nonplanarRowVector f row ≠ 0)
            (nonplanarRowRayClass P f) right ∨
        Disjoint
          (prefixStructuralClasses
            (fun row : Fin n → Fin d =>
              nonplanarRowVector f row ≠ 0)
            (nonplanarRowRayClass P f) left)
          (prefixStructuralClasses
            (fun row : Fin n → Fin d =>
              nonplanarRowVector f row ≠ 0)
            (nonplanarRowRayClass P f) right))
    (registry : ActualMarginalRayRegistry P f)
    (pre : List (Fin d))
    (tuple : Fin n → Fin d)
    (hnonzero : nonplanarRowVector f tuple ≠ 0)
    (hpre : (List.ofFn tuple).take pre.length = pre)
    (name : Fin d)
    (hindex : name.val < registry.rows.length)
    (hray :
      projectiveRay P.K (nonplanarRowVector f tuple) =
        projectiveRay P.K
          (registry.rows[name.val]'hindex))
    (known : List (List (Fin d)))
    (hknown : IsExactAdaptiveTypeLevel P f
      registry pre.length known)
    (names : List (Fin d))
    (hselected : (firstCachedTypeProgram d).run
      (name, known) = some names) :
    IsExactAdaptiveTypeRow P f registry
      pre names ∧ names.Nodup := by
  obtain ⟨hmember, hname⟩ :=
    firstCachedTypeProgram_selected d name
      known names hselected
  obtain ⟨cachedPre, hlength, hexact,
    hnodup, _⟩ := hknown.2 names hmember
  exact ⟨exactAdaptiveTypeRow_transfer_of_shared_ray_of_partition
      P f hpartition registry
      cachedPre pre hlength names hexact
      name hname hindex tuple hnonzero
      hpre hray,
    hnodup⟩

/-- The finite-frame cache-hit theorem is a specialization of the
structural partition argument. -/
theorem firstCachedTypeProgram_exact_adaptive_hit
    {d n : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (certificate : FiniteTypeStructuralCertificate P L)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (hf : NonplanarRealizable L (n + 1) f)
    (registry : ActualMarginalRayRegistry P f)
    (pre : List (Fin d))
    (tuple : Fin n → Fin d)
    (hnonzero : nonplanarRowVector f tuple ≠ 0)
    (hpre : (List.ofFn tuple).take pre.length = pre)
    (name : Fin d)
    (hindex : name.val < registry.rows.length)
    (hray :
      projectiveRay P.K (nonplanarRowVector f tuple) =
        projectiveRay P.K
          (registry.rows[name.val]'hindex))
    (known : List (List (Fin d)))
    (hknown : IsExactAdaptiveTypeLevel P f
      registry pre.length known)
    (names : List (Fin d))
    (hselected : (firstCachedTypeProgram d).run
      (name, known) = some names) :
    IsExactAdaptiveTypeRow P f registry
      pre names ∧ names.Nodup :=
  firstCachedTypeProgram_exact_adaptive_hit_of_partition
    P f (fun left right hlength =>
      certificate.prefixStructuralClasses_partition
        P L f hf left right hlength)
    registry pre tuple hnonzero hpre name hindex hray
    known hknown names hselected

/-- Even without the sharper Type Partition count, distinct
completed rows at one level are bounded by the number of subsets of
the fixed finite domain. -/
theorem exactAdaptiveTypeLevel_length_le
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (level : ℕ)
    (known : List (List (Fin d)))
    (hknown : IsExactAdaptiveTypeLevel P f registry
      level known) :
    known.length ≤ 2 ^ d := by
  have hcount := hknown.1.length_le_card
  simpa only [List.length_map,
    Fintype.card_finset, Fintype.card_fin]
    using hcount

/-- A partial exact cache level has a fixed-domain encoded size
bound. Only stored rows are paid, and each is duplicate-free. -/
theorem exactAdaptiveTypeLevel_size_le
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (level : ℕ)
    (known : List (List (Fin d)))
    (hknown : IsExactAdaptiveTypeLevel P f registry
      level known) :
    (Rows_caiChenAdaptiveExactCacheHit d).size known ≤
      2 * (2 ^ d *
        (2 * (d *
          (finBitEncodingUniformBound d + 1) + 1) +
          1) + 1) := by
  have hentry : ∀ row ∈ known,
      (Row_caiChenAdaptiveExactCacheHit d).size row ≤
        2 * (d *
          (finBitEncodingUniformBound d + 1) + 1) := by
    intro row hrow
    obtain ⟨_, _, _, hnodup, _⟩ :=
      hknown.2 row hrow
    exact physicalTypeRow_size_le d row hnodup
  have hsize := listBitEncoding_size_le
    (Row_caiChenAdaptiveExactCacheHit d) known
      (2 * (d *
        (finBitEncodingUniformBound d + 1) + 1))
      hentry
  have hcount := exactAdaptiveTypeLevel_length_le
    P f registry level known hknown
  calc
    (Rows_caiChenAdaptiveExactCacheHit d).size known ≤
        2 * (known.length *
          (2 * (d *
            (finBitEncodingUniformBound d + 1) + 1) +
            1) + 1) := hsize
    _ ≤ _ := by gcongr

/-- An aligned adaptive cache may be incomplete at every level,
but every stored row is exact at the current registry. -/
def IsExactAdaptiveTypeCache
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (cache : List (List (List (Fin d)))) : Prop :=
  cache.length = n + 1 ∧
    ∀ level : Fin (n + 1),
      IsExactAdaptiveTypeLevel P f registry
        level.val (cache[level.val]?.getD [])

/-- Completed cache entries remain valid under append-only registry
growth, independently of what other types remain undiscovered. -/
theorem IsExactAdaptiveTypeCache.of_registry_prefix
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (old newer : ActualMarginalRayRegistry P f)
    (hprefix : old.rows <+: newer.rows)
    (cache : List (List (List (Fin d))))
    (hcache : IsExactAdaptiveTypeCache P f old cache) :
    IsExactAdaptiveTypeCache P f newer cache := by
  refine ⟨hcache.1, ?_⟩
  intro level
  exact (hcache.2 level).of_registry_prefix
    P f old newer hprefix level.val
      (cache[level.val]?.getD [])

/-- Each aligned exact cache level contains at most `2^d`
completed rows. The bound depends only on the fixed domain. -/
theorem exactAdaptiveTypeCache_level_length_le
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (cache : List (List (List (Fin d))))
    (hcache : IsExactAdaptiveTypeCache P f
      registry cache)
    (index : ℕ) (hindex : index < cache.length) :
    cache[index].length ≤ 2 ^ d := by
  let level : Fin (n + 1) :=
    ⟨index, by rw [← hcache.1]; exact hindex⟩
  have hknown := hcache.2 level
  have hbound := exactAdaptiveTypeLevel_length_le
    P f registry level.val
      (cache[level.val]?.getD []) hknown
  simpa [level, List.getElem?_eq_getElem hindex]
    using hbound

private theorem flatten_length_le_of_level_bound
    {α : Type} (levels : List (List α))
    (bound : ℕ)
    (hlevel : ∀ rows ∈ levels,
      rows.length ≤ bound) :
    levels.flatten.length ≤ levels.length * bound := by
  induction levels with
  | nil => simp
  | cons rows rest ih =>
    have hrow : rows.length ≤ bound :=
      hlevel rows (by simp)
    have hrest : ∀ other ∈ rest,
        other.length ≤ bound := by
      intro other hother
      exact hlevel other (by simp [hother])
    have htail := ih hrest
    simp only [List.flatten_cons,
      List.length_append, List.length_cons,
      Nat.add_mul, one_mul]
    omega

/-- The number of completed cache entries is linear in row arity
for each fixed domain, without assuming any cache level is complete.
Every strict miss insertion must spend one of these slots. -/
theorem exactAdaptiveTypeCache_total_rows_le
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (cache : List (List (List (Fin d))))
    (hcache : IsExactAdaptiveTypeCache P f
      registry cache) :
    cache.flatten.length ≤ (n + 1) * 2 ^ d := by
  have hlevel : ∀ rows ∈ cache,
      rows.length ≤ 2 ^ d := by
    intro rows hrows
    obtain ⟨index, hindex, heq⟩ :=
      List.mem_iff_getElem.mp hrows
    subst rows
    exact exactAdaptiveTypeCache_level_length_le
      P f registry cache hcache index hindex
  have hbound := flatten_length_le_of_level_bound
    cache (2 ^ d) hlevel
  simpa only [hcache.1] using hbound

/-- The entire aligned partial exact cache has an encoded size
linear in row arity for each fixed domain. -/
theorem exactAdaptiveTypeCache_size_le
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (cache : List (List (List (Fin d))))
    (hcache : IsExactAdaptiveTypeCache P f
      registry cache) :
    (Cache d).size cache ≤
      2 * ((n + 1) *
        (2 * (2 ^ d *
          (2 * (d *
            (finBitEncodingUniformBound d + 1) + 1) +
            1) + 1) + 1) + 1) := by
  have hentry : ∀ known ∈ cache,
      (Rows_caiChenAdaptiveExactCacheHit d).size known ≤
        2 * (2 ^ d *
          (2 * (d *
            (finBitEncodingUniformBound d + 1) + 1) +
            1) + 1) := by
    intro known hknown
    obtain ⟨index, hindex, heq⟩ :=
      List.mem_iff_getElem.mp hknown
    subst known
    let level : Fin (n + 1) :=
      ⟨index, by rw [← hcache.1]; exact hindex⟩
    have hlevel : IsExactAdaptiveTypeLevel P f
        registry index cache[index] := by
      simpa [level,
        List.getElem?_eq_getElem hindex]
        using hcache.2 level
    exact exactAdaptiveTypeLevel_size_le
      P f registry index cache[index] hlevel
  have hsize := listBitEncoding_size_le
    (Rows_caiChenAdaptiveExactCacheHit d) cache
      (2 * (2 ^ d *
        (2 * (d *
          (finBitEncodingUniformBound d + 1) + 1) +
          1) + 1))
      hentry
  simpa only [hcache.1] using hsize

/-- A completed type row can be prepended after a genuine cache
miss. The row is proved complete separately; the miss establishes
only that its set of names is new at this level. -/
theorem IsExactAdaptiveTypeLevel.cons
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (level : ℕ)
    (known : List (List (Fin d)))
    (hknown : IsExactAdaptiveTypeLevel P f
      registry level known)
    (pre row : List (Fin d))
    (hlength : pre.length = level)
    (hexact : IsExactAdaptiveTypeRow P f
      registry pre row)
    (hnodup : row.Nodup)
    (hnonempty : row ≠ [])
    (hnew : row.toFinset ∉
      known.map List.toFinset) :
    IsExactAdaptiveTypeLevel P f registry
      level (row :: known) := by
  constructor
  · simpa only [List.map_cons,
      List.nodup_cons] using
        (show row.toFinset ∉
            known.map List.toFinset ∧
          (known.map List.toFinset).Nodup from
          ⟨hnew, hknown.1⟩)
  · intro selected hselected
    rcases List.mem_cons.mp hselected with
      rfl | hold
    · exact ⟨pre, hlength, hexact,
        hnodup, hnonempty⟩
    · exact hknown.2 selected hold

/-- The source-paid indexed insertion preserves the partial exact
cache invariant when the printed row is complete and new. -/
theorem insertPhysicalTypeProgram_preserves_exact_adaptive
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (cache : List (List (List (Fin d))))
    (hcache : IsExactAdaptiveTypeCache P f
      registry cache)
    (index : ℕ) (hindex : index < cache.length)
    (pre row : List (Fin d))
    (hlength : pre.length = index)
    (hexact : IsExactAdaptiveTypeRow P f
      registry pre row)
    (hnodup : row.Nodup)
    (hnonempty : row ≠ [])
    (hnew : row.toFinset ∉
      (cache[index]?.getD []).map List.toFinset) :
    IsExactAdaptiveTypeCache P f registry
      ((insertPhysicalTypeProgram d).run
        ((index, row), cache)) := by
  let level : Fin (n + 1) :=
    ⟨index, by rw [← hcache.1]; exact hindex⟩
  have hold : IsExactAdaptiveTypeLevel P f
      registry index (cache[index]?.getD []) := by
    simpa only [level] using hcache.2 level
  have hnewLevel := hold.cons P f registry
    index (cache[index]?.getD []) pre row
    hlength hexact hnodup hnonempty hnew
  rw [insertPhysicalTypeProgram_run]
  constructor
  · simpa only [List.length_set] using hcache.1
  · intro other
    by_cases heq : index = other.val
    · have hselected :
          ((cache.set index (row ::
            cache[index]?.getD []))[other.val]?).getD [] =
              row :: cache[index]?.getD [] := by
        have hother : other.val < cache.length := by
          rw [← heq]
          exact hindex
        simp [heq, hother]
      rw [hselected]
      simpa only [← heq] using hnewLevel
    · simpa [List.getElem?_set, heq]
        using hcache.2 other

/-- If a queried name is in a completed new row and the costed
lookup misses, the new row's type set is absent from the old level. -/
theorem firstCachedTypeProgram_miss_new_type
    (d : ℕ) (name : Fin d)
    (known : List (List (Fin d)))
    (row : List (Fin d))
    (hname : name ∈ row)
    (hmiss : (firstCachedTypeProgram d).run
      (name, known) = none) :
    row.toFinset ∉ known.map List.toFinset := by
  intro hmember
  obtain ⟨cached, hcached, heq⟩ :=
    List.mem_map.mp hmember
  have hcachedName : name ∈ cached := by
    have hset : name ∈ cached.toFinset := by
      rw [heq]
      simpa only [List.mem_toFinset] using hname
    simpa only [List.mem_toFinset] using hset
  have hhit :=
    (firstCachedTypeProgram_isSome_iff d
      name known).2
        ⟨cached, hcached, hcachedName⟩
  rw [hmiss] at hhit
  simp at hhit

/-- A genuine adaptive cache miss spends one of at most
`(n+1)·2^d` completed slots. This counts strict insertions, not
total recursive calls. -/
theorem insertPhysicalTypeProgram_strict_bounded_adaptive
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (registry : ActualMarginalRayRegistry P f)
    (cache : List (List (List (Fin d))))
    (hcache : IsExactAdaptiveTypeCache P f
      registry cache)
    (index : ℕ) (hindex : index < cache.length)
    (pre row : List (Fin d))
    (hlength : pre.length = index)
    (hexact : IsExactAdaptiveTypeRow P f
      registry pre row)
    (hnodup : row.Nodup)
    (name : Fin d) (hname : name ∈ row)
    (hmiss : (firstCachedTypeProgram d).run
      (name, cache[index]?.getD []) = none) :
    cache.flatten.length <
      ((insertPhysicalTypeProgram d).run
        ((index, row), cache)).flatten.length ∧
    ((insertPhysicalTypeProgram d).run
        ((index, row), cache)).flatten.length ≤
          (n + 1) * 2 ^ d := by
  have hnew := firstCachedTypeProgram_miss_new_type
    d name (cache[index]?.getD []) row hname hmiss
  have hfaithful :=
    insertPhysicalTypeProgram_preserves_exact_adaptive
      P f registry cache hcache index hindex
      pre row hlength hexact hnodup
      (List.ne_nil_of_mem hname) hnew
  have hstep :=
    insertPhysicalTypeProgram_total_rows_succ
      d index row cache hindex
  constructor
  · omega
  · exact exactAdaptiveTypeCache_total_rows_le
      P f registry _ hfaithful

end SymPlGH.Problem.CaiChen
