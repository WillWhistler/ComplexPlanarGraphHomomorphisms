module

public import SymPlGH.Problem.CaiChen.CaiChenTypeSplitInterface
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.FramedListFilter
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.Natural

/-!
# Source-paid lookup in the Cai–Chen type cache

Each stored type is a physical framed row of class labels. The
lookup compares a queried label with each row, keeps matching rows,
and returns the first. Its standard-TM2 program is total on malformed
or duplicate rows. Semantic correctness under Type Partition is
proved separately from the physical scan.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Complexity.Structured
open SymPlGH.Complexity

abbrev CaiChenTypeCacheProgram.Class (d : ℕ) := finBitEncoding d
open CaiChenTypeCacheProgram
abbrev TypeRow (d : ℕ) :=
  listBitEncoding (Class d)
abbrev TypeRows (d : ℕ) :=
  listBitEncoding (TypeRow d)
abbrev Pair_caiChenTypeCacheProgram (d : ℕ) :=
  prodBitEncoding (Class d) (TypeRow d)
abbrev Input_caiChenTypeCacheProgram (d : ℕ) :=
  prodBitEncoding (Class d) (TypeRows d)

/-- Exact class-label membership in one physically framed type row. -/
noncomputable def classMemberProgram (d : ℕ) :
    Program (Fin d × List (Fin d)) Bool
      (Pair_caiChenTypeCacheProgram d) boolBitEncoding := by
  let C := Class d
  let R := TypeRow d
  let In := Pair_caiChenTypeCacheProgram d
  let row : Program _ (List (Fin d)) In R :=
    projectSecond C R
  let index : Program _ ℕ In natBitEncoding :=
    firstIndexFramedList C
  let length : Program _ ℕ In natBitEncoding :=
    (lengthFramedList C).comp row
  exact (lessThan.comp (index.fanout length)).transport
    (fun input => decide (input.1 ∈ input.2))
    (fun input => by
      rcases input with ⟨classId, typeRow⟩
      simp [index, length, row,
        List.idxOf_lt_length_iff])

/-- The class member program decides membership in a class of the type row. -/
@[simp] theorem classMemberProgram_run
    (d : ℕ) (classId : Fin d)
    (typeRow : List (Fin d)) :
    (classMemberProgram d).run
        (classId, typeRow) =
      decide (classId ∈ typeRow) := rfl

/-- Return the first cached physical type containing the queried
label, or `none` if no stored row contains it. -/
noncomputable def firstCachedTypeProgram (d : ℕ) :
    Program
      (Fin d × List (List (Fin d)))
      (Option (List (Fin d)))
      (Input_caiChenTypeCacheProgram d)
      (optionBitEncoding (TypeRow d)) := by
  let C := Class d
  let R := TypeRow d
  let Rs := TypeRows d
  let In := Input_caiChenTypeCacheProgram d
  let paired : Program _
      (List (Fin d × List (Fin d)))
      In (listBitEncoding (Pair_caiChenTypeCacheProgram d)) :=
    retainedWordRow (Program.identity (Pair_caiChenTypeCacheProgram d))
  let accepted : Program _
      (List (Fin d × List (Fin d)))
      In (listBitEncoding (Pair_caiChenTypeCacheProgram d)) :=
    (filterFramedList (classMemberProgram d)).comp
      paired
  let rows : Program _ (List (List (Fin d)))
      In Rs :=
    (mapFramedList (projectSecond C R)).comp
      accepted
  exact (selectOptionalFramedList R).comp
    ((constant In natBitEncoding 0).fanout rows)

/-- The cached type program finds the first known type containing the class. -/
@[simp] theorem firstCachedTypeProgram_run
    (d : ℕ) (classId : Fin d)
    (known : List (List (Fin d))) :
    (firstCachedTypeProgram d).run
        (classId, known) =
      (known.filter fun row =>
        decide (classId ∈ row)).head? := by
  have hselected :
      (((known.map fun row =>
          (classId, row)).filter
          (classMemberProgram d).run).map
            Prod.snd) =
        known.filter (fun row =>
          decide (classId ∈ row)) := by
    induction known with
    | nil => rfl
    | cons row rest ih =>
        simp only [List.map_cons, List.filter_cons,
          classMemberProgram_run]
        by_cases h : classId ∈ row <;>
          simp [h, ih]
  simp only [firstCachedTypeProgram,
    Program.comp_run, Program.fanout_run,
    constant_run, retainedWordRow_run,
    filterFramedList_run, mapFramedList_run,
    selectOptionalFramedList_run,
    Program.identity_run]
  have hproj :
      (projectSecond (Class d) (TypeRow d)).run =
      (Prod.snd :
        Fin d × List (Fin d) → List (Fin d)) := by
    funext pair
    rfl
  rw [hproj, hselected]
  simp only [List.head?_eq_getElem?]

/-- A returned row is one of the physical cached rows and contains
the queried label. No well-formedness assumption on the cache is
needed for this source-paid selection theorem. -/
theorem firstCachedTypeProgram_selected
    (d : ℕ) (classId : Fin d)
    (known : List (List (Fin d)))
    (row : List (Fin d))
    (hselected :
      (firstCachedTypeProgram d).run
        (classId, known) = some row) :
    row ∈ known ∧ classId ∈ row := by
  rw [firstCachedTypeProgram_run] at hselected
  have hmember : row ∈
      known.filter (fun candidate =>
        decide (classId ∈ candidate)) :=
    List.mem_of_mem_head? (by
      simpa [Option.mem_def] using hselected)
  obtain ⟨hknown, hdecide⟩ :=
    List.mem_filter.mp hmember
  exact ⟨hknown, of_decide_eq_true hdecide⟩

/-- A cache hit exists exactly when some stored physical row contains
the queried class label. -/
theorem firstCachedTypeProgram_isSome_iff
    (d : ℕ) (classId : Fin d)
    (known : List (List (Fin d))) :
    ((firstCachedTypeProgram d).run
      (classId, known)).isSome = true ↔
        ∃ row ∈ known, classId ∈ row := by
  rw [firstCachedTypeProgram_run]
  constructor
  · intro hsome
    cases hlist : known.filter (fun row =>
        decide (classId ∈ row)) with
    | nil => simp [hlist] at hsome
    | cons row rest =>
        have hmember : row ∈
            known.filter (fun candidate =>
              decide (classId ∈ candidate)) := by
          rw [hlist]
          simp
        obtain ⟨hknown, hdecide⟩ :=
          List.mem_filter.mp hmember
        exact ⟨row, hknown,
          of_decide_eq_true hdecide⟩
  · rintro ⟨row, hknown, hclass⟩
    have hmember : row ∈
        known.filter (fun candidate =>
          decide (classId ∈ candidate)) :=
      List.mem_filter.mpr
        ⟨hknown, decide_eq_true hclass⟩
    have hne := List.ne_nil_of_mem hmember
    exact Option.isSome_iff_ne_none.mpr
      (fun hhead =>
        hne (List.head?_eq_none_iff.mp hhead))

/-- When every cached row faithfully represents a genuine prefix
type at the requested level, a cache hit must represent the exact
type of the queried supported prefix. -/
theorem firstCachedTypeProgram_correct_of_partition
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (hpartition : IsPrefixTypePartition support label)
    (pre : List (Fin d))
    (tuple : Fin n → Fin d)
    (hsupport : support tuple)
    (hprefix :
      (List.ofFn tuple).take pre.length = pre)
    (known : List (List (Fin d)))
    (hfaithful : ∀ row ∈ known,
      ∃ cachedPre : List (Fin d),
        cachedPre.length = pre.length ∧
          row.toFinset =
            prefixType support label cachedPre)
    (row : List (Fin d))
    (hselected :
      (firstCachedTypeProgram d).run
        (label tuple, known) = some row) :
    row.toFinset = prefixType support label pre := by
  classical
  obtain ⟨hrowKnown, hclassRow⟩ :=
    firstCachedTypeProgram_selected d
      (label tuple) known row hselected
  obtain ⟨cachedPre, hlength, hrepr⟩ :=
    hfaithful row hrowKnown
  have hclassCached : label tuple ∈
      prefixType support label cachedPre := by
    rw [← hrepr]
    simpa only [List.mem_toFinset] using hclassRow
  have hclassTarget : label tuple ∈
      prefixType support label pre :=
    label_mem_prefixType support label pre tuple
      hsupport hprefix
  have hsame := prefixType_eq_of_shared_label
    support label hpartition pre cachedPre
      hlength.symm (label tuple)
        hclassTarget hclassCached
  exact hrepr.trans hsame.symm

end SymPlGH.Problem.CaiChen
