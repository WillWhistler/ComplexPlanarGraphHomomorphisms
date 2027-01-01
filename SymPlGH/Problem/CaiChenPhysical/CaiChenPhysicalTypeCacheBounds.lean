module

public import SymPlGH.Problem.CaiChen.CaiChenTypeMissExpansionProgram
public import SymPlGH.Encoding.FinListUniformSize

/-!
# Physical Cai–Chen type-cache bounds

The recursive type search stores one framed list of class-label rows
per prefix length. Distinct stored rows represent distinct nonempty
semantic types; each row contains each finite-domain class at most
once. Type Partition then bounds each level by the domain size.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Complexity.Structured

abbrev F_caiChenPhysicalTypeCacheBounds (d : ℕ) := finBitEncoding d
abbrev Row_caiChenPhysicalTypeCacheBounds (d : ℕ) :=
  listBitEncoding (F_caiChenPhysicalTypeCacheBounds d)
abbrev Rows_caiChenPhysicalTypeCacheBounds (d : ℕ) :=
  listBitEncoding (Row_caiChenPhysicalTypeCacheBounds d)
abbrev CaiChenPhysicalTypeCacheBounds.Cache (d : ℕ) :=
  listBitEncoding (Rows_caiChenPhysicalTypeCacheBounds d)
open CaiChenPhysicalTypeCacheBounds

/-- A physical level contains distinct genuine nonempty types and
does not repeat a class within any type row. -/
def IsFaithfulPhysicalTypeRows
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (level : ℕ)
    (rows : List (List (Fin d))) : Prop :=
  (rows.map List.toFinset).Nodup ∧
    ∀ row ∈ rows,
      row.Nodup ∧
        row.toFinset ∈ levelTypes
          support label level

/-- A faithful physical level has at most d distinct rows. -/
theorem faithfulPhysicalTypeRows_length_le_domain
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (hpartition : IsPrefixTypePartition
      support label)
    (level : ℕ)
    (rows : List (List (Fin d)))
    (hrows : IsFaithfulPhysicalTypeRows
      support label level rows) :
    rows.length ≤ d := by
  classical
  have hsubset :
      (rows.map List.toFinset).toFinset ⊆
        levelTypes support label level := by
    intro typeSet htype
    obtain ⟨row, hrow, rfl⟩ :=
      List.mem_map.mp
        (List.mem_toFinset.mp htype)
    exact (hrows.2 row hrow).2
  have hcard :=
    (Finset.card_le_card hsubset).trans
      (levelTypes_card_le_domain
        support label hpartition level)
  simpa only [List.toFinset_card_of_nodup
    hrows.1, List.length_map] using hcard

/-- A duplicate-free class row has a fixed-domain bit bound. -/
theorem physicalTypeRow_size_le
    (d : ℕ) (row : List (Fin d))
    (hrow : row.Nodup) :
    (Row_caiChenPhysicalTypeCacheBounds d).size row ≤
      2 * (d *
        (finBitEncodingUniformBound d + 1) + 1) := by
  have hcount : row.length ≤ d := by
    simpa using hrow.length_le_card
  calc
    (Row_caiChenPhysicalTypeCacheBounds d).size row ≤
        2 * (row.length *
          (finBitEncodingUniformBound d + 1) +
            1) :=
      finListBitEncoding_size_le_uniformBound
        d row
    _ ≤ _ := by gcongr

/-- A faithful physical level has a constant bit bound depending on
the fixed domain. -/
theorem faithfulPhysicalTypeRows_size_le
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (hpartition : IsPrefixTypePartition
      support label)
    (level : ℕ)
    (rows : List (List (Fin d)))
    (hrows : IsFaithfulPhysicalTypeRows
      support label level rows) :
    (Rows_caiChenPhysicalTypeCacheBounds d).size rows ≤
      2 * (d *
        (2 * (d *
          (finBitEncodingUniformBound d + 1) +
            1) + 1) + 1) := by
  have hcount :=
    faithfulPhysicalTypeRows_length_le_domain
      support label hpartition level rows hrows
  have hentry : ∀ row ∈ rows,
      (Row_caiChenPhysicalTypeCacheBounds d).size row ≤
        2 * (d *
          (finBitEncodingUniformBound d + 1) +
            1) := by
    intro row hrow
    exact physicalTypeRow_size_le d row
      (hrows.2 row hrow).1
  calc
    (Rows_caiChenPhysicalTypeCacheBounds d).size rows ≤
        2 * (rows.length *
          (2 * (d *
            (finBitEncodingUniformBound d + 1) +
              1) + 1) + 1) :=
      listBitEncoding_size_le (Row_caiChenPhysicalTypeCacheBounds d) rows
        (2 * (d *
          (finBitEncodingUniformBound d + 1) +
            1)) hentry
    _ ≤ _ := by gcongr

/-- The outer physical cache has exactly one level per prefix length.
Each entry is checked at its corresponding semantic level. -/
def IsFaithfulPhysicalTypeCache
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (cache : List (List (List (Fin d)))) : Prop :=
  cache.length = n + 1 ∧
    ∀ level : Fin (n + 1),
      IsFaithfulPhysicalTypeRows support label
        level.val
          (cache[level.val]?.getD [])

/-- An in-range physical cache entry carries the semantic invariant
for its actual prefix length. -/
theorem faithfulPhysicalTypeCache_level
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (cache : List (List (List (Fin d))))
    (hcache : IsFaithfulPhysicalTypeCache
      support label cache)
    (index : ℕ) (hindex : index < cache.length) :
    IsFaithfulPhysicalTypeRows support label
      index cache[index] := by
  let level : Fin (n + 1) :=
    ⟨index, by rw [← hcache.1]; exact hindex⟩
  have h := hcache.2 level
  simpa [level, List.getElem?_eq_getElem hindex]
    using h

/-- At every level, the physical list contains at most d type rows. -/
theorem faithfulPhysicalTypeCache_level_count
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (hpartition : IsPrefixTypePartition
      support label)
    (cache : List (List (List (Fin d))))
    (hcache : IsFaithfulPhysicalTypeCache
      support label cache)
    (index : ℕ) (hindex : index < cache.length) :
    cache[index].length ≤ d :=
  faithfulPhysicalTypeRows_length_le_domain
    support label hpartition index cache[index]
    (faithfulPhysicalTypeCache_level
      support label cache hcache index hindex)

/-- A list of bounded-size levels has a bounded number of flattened
rows. This elementary bound is independent of the semantic labels. -/
private theorem flatten_length_le_of_level_bound
    {α : Type} (levels : List (List α))
    (bound : ℕ)
    (hlevel : ∀ rows ∈ levels,
      rows.length ≤ bound) :
    levels.flatten.length ≤
      levels.length * bound := by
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

/-- The full physical cache stores at most (n+1)d type rows. -/
theorem faithfulPhysicalTypeCache_total_rows_le
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (hpartition : IsPrefixTypePartition
      support label)
    (cache : List (List (List (Fin d))))
    (hcache : IsFaithfulPhysicalTypeCache
      support label cache) :
    cache.flatten.length ≤
      (n + 1) * d := by
  have hlevel : ∀ rows ∈ cache,
      rows.length ≤ d := by
    intro rows hrows
    obtain ⟨index, hindex, heq⟩ :=
      List.mem_iff_getElem.mp hrows
    subst rows
    exact faithfulPhysicalTypeCache_level_count
      support label hpartition cache hcache
      index hindex
  have hbound :=
    flatten_length_le_of_level_bound
      cache d hlevel
  simpa only [hcache.1] using hbound

/-- The entire aligned cache has a bit bound linear in the physical
variable count, for each fixed finite domain. -/
theorem faithfulPhysicalTypeCache_size_le
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (hpartition : IsPrefixTypePartition
      support label)
    (cache : List (List (List (Fin d))))
    (hcache : IsFaithfulPhysicalTypeCache
      support label cache) :
    (Cache d).size cache ≤
      2 * ((n + 1) *
        (2 * (d *
          (2 * (d *
            (finBitEncodingUniformBound d + 1) +
              1) + 1) + 1) + 1) + 1) := by
  let C := 2 * (d *
    (2 * (d *
      (finBitEncodingUniformBound d + 1) +
        1) + 1) + 1)
  have hlevel : ∀ rows ∈ cache,
      (Rows_caiChenPhysicalTypeCacheBounds d).size rows ≤ C := by
    intro rows hrows
    obtain ⟨index, hindex, heq⟩ :=
      List.mem_iff_getElem.mp hrows
    subst rows
    exact faithfulPhysicalTypeRows_size_le
      support label hpartition index
      cache[index]
      (faithfulPhysicalTypeCache_level
        support label cache hcache index hindex)
  have hsize := listBitEncoding_size_le
    (Rows_caiChenPhysicalTypeCacheBounds d) cache C hlevel
  rw [hcache.1] at hsize
  exact hsize

end SymPlGH.Problem.CaiChen
