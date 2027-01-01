module

public import SymPlGH.Complexity.Structured.FramedListDedup
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Deduplication while retaining a payload

The first occurrence of each key is kept with its original entry.
The key is computed by a supplied standard polynomial-time program.
This is useful when a value-class enumerator must retain a witness or
a second weight along with each distinct class name.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- Keep the first entry for each computed key. -/
noncomputable def dedupFramedListByKey
    {Entry Key : Type} [DecidableEq Key]
    (entryEncoding : BitEncoding Entry)
    (keyEncoding : BitEncoding Key)
    (key : Program Entry Key entryEncoding keyEncoding) :
    Program (List Entry) (List Entry)
      (listBitEncoding entryEncoding)
      (listBitEncoding entryEncoding) := by
  let E := listBitEncoding entryEncoding
  let K := listBitEncoding keyEncoding
  let I := prodBitEncoding natBitEncoding entryEncoding
  let C := prodBitEncoding K I
  let row : Program (List Key × (ℕ × Entry))
      (List Entry) C E := by
    let keys : Program (List Key × (ℕ × Entry)) (List Key) C K :=
      projectFirst K I
    let pair : Program (List Key × (ℕ × Entry))
        (ℕ × Entry) C I := projectSecond K I
    let index : Program (List Key × (ℕ × Entry))
        ℕ C natBitEncoding :=
      (projectFirst natBitEncoding entryEncoding).comp pair
    let entry : Program (List Key × (ℕ × Entry))
        Entry C entryEncoding :=
      (projectSecond natBitEncoding entryEncoding).comp pair
    let first := (firstIndexFramedList keyEncoding).comp
      ((key.comp entry).fanout keys)
    let isFirst := equal.comp (index.fanout first)
    exact (selectByBool E).comp
      (isFirst.fanout
        (((singletonFramedList entryEncoding).comp entry).fanout
          (constant C E [])))
  exact (flattenFramedList entryEncoding).comp
    ((retainedWordRow row).comp
      ((mapFramedList key).fanout
        (enumerateFramedList entryEncoding)))

/-- The program keeps each entry whose key occurs there for the first time, preserving order. -/
@[simp] theorem dedupFramedListByKey_run
    {Entry Key : Type} [DecidableEq Key]
    (entryEncoding : BitEncoding Entry)
    (keyEncoding : BitEncoding Key)
    (key : Program Entry Key entryEncoding keyEncoding)
    (entries : List Entry) :
    (dedupFramedListByKey entryEncoding keyEncoding key).run
        entries =
      (entries.mapIdx fun index entry =>
        if index = (entries.map key.run).idxOf (key.run entry)
        then [entry] else []).flatten := by
  simp [dedupFramedListByKey, List.mapIdx_eq_ofFn,
    Function.comp_def]

/-- The retained entries' key list is the ordinary duplicate-free
key list, in the same first-occurrence order. -/
theorem dedupFramedListByKey_map_keys
    {Entry Key : Type} [DecidableEq Key]
    (entryEncoding : BitEncoding Entry)
    (keyEncoding : BitEncoding Key)
    (key : Program Entry Key entryEncoding keyEncoding)
    (entries : List Entry) :
    ((dedupFramedListByKey entryEncoding keyEncoding key).run
      entries).map key.run =
      (dedupFramedList keyEncoding).run
        (entries.map key.run) := by
  rw [dedupFramedListByKey_run, dedupFramedList_run]
  simp [List.map_flatten, List.mapIdx_eq_ofFn,
    List.map_ofFn, Function.comp_def]
  congr 1
  apply congrArg List.ofFn
  funext index
  split_ifs <;> simp

/-- The keys of the entries kept by key deduplication are pairwise distinct. -/
theorem dedupFramedListByKey_keys_nodup
    {Entry Key : Type} [DecidableEq Key]
    (entryEncoding : BitEncoding Entry)
    (keyEncoding : BitEncoding Key)
    (key : Program Entry Key entryEncoding keyEncoding)
    (entries : List Entry) :
    (((dedupFramedListByKey entryEncoding keyEncoding key).run
      entries).map key.run).Nodup := by
  rw [dedupFramedListByKey_map_keys]
  exact dedupFramedList_run_nodup
    keyEncoding (entries.map key.run)

/-- Key deduplication keeps exactly the set of keys of the input entries. -/
theorem mem_keys_dedupFramedListByKey
    {Entry Key : Type} [DecidableEq Key]
    (entryEncoding : BitEncoding Entry)
    (keyEncoding : BitEncoding Key)
    (key : Program Entry Key entryEncoding keyEncoding)
    (entries : List Entry) (target : Key) :
    target ∈
        ((dedupFramedListByKey entryEncoding keyEncoding key).run
          entries).map key.run ↔
      target ∈ entries.map key.run := by
  rw [dedupFramedListByKey_map_keys]
  exact mem_dedupFramedList_run keyEncoding
    (entries.map key.run) target

/-- Every retained entry is an actual input entry. -/
theorem mem_dedupFramedListByKey_run
    {Entry Key : Type} [DecidableEq Key]
    (entryEncoding : BitEncoding Entry)
    (keyEncoding : BitEncoding Key)
    (key : Program Entry Key entryEncoding keyEncoding)
    (entries : List Entry) (entry : Entry)
    (hentry : entry ∈
      (dedupFramedListByKey entryEncoding keyEncoding key).run
        entries) :
    entry ∈ entries := by
  rw [dedupFramedListByKey_run] at hentry
  obtain ⟨row, hrow, hmem⟩ := List.mem_flatten.mp hentry
  obtain ⟨index, hindex, heq⟩ := List.mem_mapIdx.mp hrow
  by_cases hfirst :
      index = (entries.map key.run).idxOf (key.run entries[index])
  · simp only [ite_eq_left hfirst] at heq
    rw [← heq] at hmem
    have hv : entry = entries[index] := by simpa using hmem
    exact hv ▸ List.getElem_mem hindex
  · simp only [ite_eq_right hfirst] at heq
    rw [← heq] at hmem
    simp at hmem

end SymPlGH.Complexity.Structured
