module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeCacheBounds
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListSet
public import SymPlGH.Complexity.Structured.FramedListSelect

/-!
# Source-paid insertion into the physical Cai–Chen type cache

A cache miss prints one new physical type row. The update machine
selects the requested level, prepends the new row, and replaces that
one level in the aligned outer cache. Its loop counts come from the
encoded cache and row; an out-of-range level leaves the cache intact.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity

abbrev F_caiChenPhysicalTypeCacheUpdate (d : ℕ) := finBitEncoding d
abbrev Row_caiChenPhysicalTypeCacheUpdate (d : ℕ) :=
  listBitEncoding (F_caiChenPhysicalTypeCacheUpdate d)
abbrev Rows_caiChenPhysicalTypeCacheUpdate (d : ℕ) :=
  listBitEncoding (Row_caiChenPhysicalTypeCacheUpdate d)
abbrev CaiChenPhysicalTypeCacheUpdate.Cache (d : ℕ) :=
  listBitEncoding (Rows_caiChenPhysicalTypeCacheUpdate d)
open CaiChenPhysicalTypeCacheUpdate
abbrev Key_caiChenPhysicalTypeCacheUpdate (d : ℕ) :=
  prodBitEncoding natBitEncoding (Row_caiChenPhysicalTypeCacheUpdate d)
abbrev Input_caiChenPhysicalTypeCacheUpdate (d : ℕ) :=
  prodBitEncoding (Key_caiChenPhysicalTypeCacheUpdate d) (Cache d)

/-- Prepend one physical type row to an existing list at a level. -/
noncomputable def prependTypeRowProgram (d : ℕ) :
    Program
      (List (Fin d) × List (List (Fin d)))
      (List (List (Fin d)))
      (prodBitEncoding (Row_caiChenPhysicalTypeCacheUpdate d) (Rows_caiChenPhysicalTypeCacheUpdate d))
      (Rows_caiChenPhysicalTypeCacheUpdate d) := by
  let row : Program _ (List (Fin d))
      (prodBitEncoding (Row_caiChenPhysicalTypeCacheUpdate d) (Rows_caiChenPhysicalTypeCacheUpdate d))
      (Row_caiChenPhysicalTypeCacheUpdate d) :=
    projectFirst (Row_caiChenPhysicalTypeCacheUpdate d) (Rows_caiChenPhysicalTypeCacheUpdate d)
  let old : Program _ (List (List (Fin d)))
      (prodBitEncoding (Row_caiChenPhysicalTypeCacheUpdate d) (Rows_caiChenPhysicalTypeCacheUpdate d))
      (Rows_caiChenPhysicalTypeCacheUpdate d) :=
    projectSecond (Row_caiChenPhysicalTypeCacheUpdate d) (Rows_caiChenPhysicalTypeCacheUpdate d)
  let singleton : Program _
      (List (List (Fin d)))
      (prodBitEncoding (Row_caiChenPhysicalTypeCacheUpdate d) (Rows_caiChenPhysicalTypeCacheUpdate d))
      (Rows_caiChenPhysicalTypeCacheUpdate d) :=
    (singletonFramedList (Row_caiChenPhysicalTypeCacheUpdate d)).comp row
  exact (appendFramedList (Row_caiChenPhysicalTypeCacheUpdate d)).comp
    (singleton.fanout old)

/-- The prepend program adds a type row to the cache. -/
@[simp] theorem prependTypeRowProgram_run
    (d : ℕ) (row : List (Fin d))
    (old : List (List (Fin d))) :
    (prependTypeRowProgram d).run
      (row, old) = row :: old := by
  simp [prependTypeRowProgram]

/-- Replace one physical cache level with its old rows prefixed by
the new type row. Missing levels are left untouched by List.set. -/
noncomputable def insertPhysicalTypeProgram (d : ℕ) :
    Program
      ((ℕ × List (Fin d)) ×
        List (List (List (Fin d))))
      (List (List (List (Fin d))))
      (Input_caiChenPhysicalTypeCacheUpdate d) (Cache d) := by
  let In := Input_caiChenPhysicalTypeCacheUpdate d
  let key : Program _ (ℕ × List (Fin d))
      In (Key_caiChenPhysicalTypeCacheUpdate d) :=
    projectFirst (Key_caiChenPhysicalTypeCacheUpdate d) (Cache d)
  let cache : Program _
      (List (List (List (Fin d))))
      In (Cache d) :=
    projectSecond (Key_caiChenPhysicalTypeCacheUpdate d) (Cache d)
  let index : Program _ ℕ In natBitEncoding :=
    (projectFirst natBitEncoding (Row_caiChenPhysicalTypeCacheUpdate d)).comp
      key
  let row : Program _ (List (Fin d)) In
      (Row_caiChenPhysicalTypeCacheUpdate d) :=
    (projectSecond natBitEncoding (Row_caiChenPhysicalTypeCacheUpdate d)).comp
      key
  let oldOption : Program _
      (Option (List (List (Fin d))))
      In (optionBitEncoding (Rows_caiChenPhysicalTypeCacheUpdate d)) :=
    (selectOptionalFramedList (Rows_caiChenPhysicalTypeCacheUpdate d)).comp
      (index.fanout cache)
  let old : Program _
      (List (List (Fin d))) In (Rows_caiChenPhysicalTypeCacheUpdate d) :=
    (optionGetD (Rows_caiChenPhysicalTypeCacheUpdate d) []).comp oldOption
  let newLevel : Program _
      (List (List (Fin d))) In (Rows_caiChenPhysicalTypeCacheUpdate d) :=
    (prependTypeRowProgram d).comp
      (row.fanout old)
  exact (setFramedList (Rows_caiChenPhysicalTypeCacheUpdate d)).comp
    ((index.fanout newLevel).fanout cache)

/-- The insertion program adds the row to the type cache at the given index. -/
@[simp] theorem insertPhysicalTypeProgram_run
    (d index : ℕ)
    (row : List (Fin d))
    (cache : List (List (List (Fin d)))) :
    (insertPhysicalTypeProgram d).run
      ((index, row), cache) =
        cache.set index
          (row :: cache[index]?.getD []) := by
  simp [insertPhysicalTypeProgram]

/-- A genuinely new nonempty type can be prepended to a faithful
physical level. Disjointness certifies that its semantic set was not
already represented; its own row must be duplicate-free. -/
theorem faithfulPhysicalTypeRows_cons
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (level : ℕ)
    (known : List (List (Fin d)))
    (hknown : IsFaithfulPhysicalTypeRows
      support label level known)
    (row : List (Fin d))
    (hrowNodup : row.Nodup)
    (hrowType : row.toFinset ∈
      levelTypes support label level)
    (hnew : ∀ cached ∈ known,
      Disjoint row.toFinset cached.toFinset) :
    IsFaithfulPhysicalTypeRows
      support label level (row :: known) := by
  classical
  have hnonempty : row.toFinset.Nonempty :=
    (Finset.mem_filter.mp hrowType).2
  obtain ⟨classId, hclass⟩ := hnonempty
  have hnot : row.toFinset ∉
      known.map List.toFinset := by
    intro hmember
    obtain ⟨cached, hcached, heq⟩ :=
      List.mem_map.mp hmember
    have hcachedClass : classId ∈
        cached.toFinset := by
      rw [heq]
      exact hclass
    exact (Finset.disjoint_left.mp
      (hnew cached hcached)) hclass
        hcachedClass
  constructor
  · simpa only [List.map_cons,
      List.nodup_cons] using
        (show row.toFinset ∉
            known.map List.toFinset ∧
              (known.map List.toFinset).Nodup
          from ⟨hnot, hknown.1⟩)
  · intro selected hselected
    rcases List.mem_cons.mp hselected with
      rfl | hold
    · exact ⟨hrowNodup, hrowType⟩
    · exact hknown.2 selected hold

/-- The source-paid indexed cache insertion preserves the aligned
physical type-cache invariant when its new row is a genuinely new
type at the chosen in-range level. -/
theorem insertPhysicalTypeProgram_preserves
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (cache : List (List (List (Fin d))))
    (hcache : IsFaithfulPhysicalTypeCache
      support label cache)
    (index : ℕ) (hindex : index < cache.length)
    (row : List (Fin d))
    (hrowNodup : row.Nodup)
    (hrowType : row.toFinset ∈
      levelTypes support label index)
    (hnew : ∀ cached ∈
      cache[index]?.getD [],
      Disjoint row.toFinset cached.toFinset) :
    IsFaithfulPhysicalTypeCache support label
      ((insertPhysicalTypeProgram d).run
        ((index, row), cache)) := by
  have hold : IsFaithfulPhysicalTypeRows
      support label index
        (cache[index]?.getD []) := by
    let level : Fin (n + 1) :=
      ⟨index, by rw [← hcache.1]; exact hindex⟩
    simpa only [level] using hcache.2 level
  have hnewLevel : IsFaithfulPhysicalTypeRows
      support label index
        (row :: cache[index]?.getD []) :=
    faithfulPhysicalTypeRows_cons support label
      index (cache[index]?.getD []) hold
      row hrowNodup hrowType hnew
  rw [insertPhysicalTypeProgram_run]
  constructor
  · simpa only [List.length_set] using hcache.1
  · intro level
    by_cases heq : index = level.val
    · have hselected :
          ((cache.set index (row ::
            cache[index]?.getD []))[level.val]?).getD [] =
            row :: cache[index]?.getD [] := by
        have hlevel : level.val < cache.length := by
          rw [← heq]
          exact hindex
        simp [heq, hlevel]
      rw [hselected]
      simpa only [← heq] using hnewLevel
    · simpa [List.getElem?_set,
        heq] using hcache.2 level

/-- Replacing one in-range cache level by the same level with one
new row increases the total physical row count by exactly one. -/
private theorem flatten_length_set_cons
    {α : Type} (newRow : α)
    (cache : List (List α))
    (index : ℕ) (hindex : index < cache.length) :
    (cache.set index
      (newRow :: cache[index]?.getD [])).flatten.length =
        cache.flatten.length + 1 := by
  induction cache generalizing index with
  | nil => simp at hindex
  | cons old rest ih =>
      cases index with
      | zero =>
          simp [List.length_append]
      | succ index =>
          have hrest : index < rest.length := by
            simpa using hindex
          have htail := ih index hrest
          simpa [List.length_append,
            Nat.add_assoc, Nat.add_comm,
            Nat.add_left_comm] using htail

/-- Every successful source-paid insertion spends exactly one
physical cache row. -/
theorem insertPhysicalTypeProgram_total_rows_succ
    (d index : ℕ)
    (row : List (Fin d))
    (cache : List (List (List (Fin d))))
    (hindex : index < cache.length) :
    ((insertPhysicalTypeProgram d).run
      ((index, row), cache)).flatten.length =
        cache.flatten.length + 1 := by
  rw [insertPhysicalTypeProgram_run]
  exact flatten_length_set_cons row cache
    index hindex

end SymPlGH.Problem.CaiChen
