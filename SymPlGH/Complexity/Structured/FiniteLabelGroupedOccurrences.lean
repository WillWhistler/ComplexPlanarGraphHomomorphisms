module

public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.RetainedFramedFilter
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.Finite
public import Mathlib.Data.List.Sort

/-!
# Source-paid grouping of finite-label occurrences

For a fixed finite label set, the machine enumerates the physical
frames of a variable-length incidence row. It then filters the indexed
occurrences once per label and concatenates the blocks. Each output
index comes from an input frame, and the number of label passes is
fixed when the machine is constructed.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH

abbrev FiniteLabelGroupedOccurrences.Label (v : ℕ) := finBitEncoding v
open FiniteLabelGroupedOccurrences
abbrev FiniteLabelGroupedOccurrences.Occurrence (v : ℕ) := ℕ × Fin v
abbrev OccurrenceEncoding (v : ℕ) :=
  prodBitEncoding natBitEncoding (Label v)
abbrev FiniteLabelGroupedOccurrences.Occurrences (v : ℕ) :=
  listBitEncoding (OccurrenceEncoding v)

/-- Filter an indexed incidence row to one requested fixed-domain label.
The complete row is retained as physical input to the filter. -/
noncomputable def finiteLabelOccurrenceBlockProgram (v : ℕ) :
    Program (List (Occurrence v) × Fin v) (List (Occurrence v))
      (prodBitEncoding (Occurrences v) (Label v))
      (Occurrences v) := by
  let E := OccurrenceEncoding v
  let L := Occurrences v
  let K := Label v
  let R := prodBitEncoding L K
  let input := prodBitEncoding R E
  let source : Program (List (Occurrence v) × Fin v)
      (List (Occurrence v)) R L := projectFirst L K
  let key : Program ((List (Occurrence v) × Fin v) × Occurrence v)
      (Fin v) input K :=
    (projectSecond L K).comp (projectFirst R E)
  let label : Program ((List (Occurrence v) × Fin v) × Occurrence v)
      (Fin v) input K :=
    (projectSecond natBitEncoding K).comp (projectSecond R E)
  let equal : Program (Fin v × Fin v) Bool
      (prodBitEncoding K K) boolBitEncoding :=
    ofFiniteDomain (prodBitEncoding K K) boolBitEncoding
      (fun pair => decide (pair.1 = pair.2))
  let predicate : Program
      ((List (Occurrence v) × Fin v) × Occurrence v) Bool
      input boolBitEncoding := equal.comp (key.fanout label)
  exact retainedFramedFilter R E source predicate

/-- The program keeps the occurrences of the given label. -/
@[simp] theorem finiteLabelOccurrenceBlockProgram_run
    (v : ℕ) (entries : List (Occurrence v)) (label : Fin v) :
    (finiteLabelOccurrenceBlockProgram v).run (entries, label) =
      entries.filter (fun entry => decide (label = entry.2)) := by
  simp [finiteLabelOccurrenceBlockProgram]

/-- Group all occurrences of a variable-length row by their labels,
returning each physical zero-based position together with its label. -/
noncomputable def finiteLabelGroupedOccurrencesProgram (v : ℕ) :
    Program (List (Fin v)) (List (Occurrence v))
      (listBitEncoding (Label v)) (Occurrences v) := by
  let K := Label v
  let E := OccurrenceEncoding v
  let input := listBitEncoding K
  let enumerated := enumerateFramedList K
  let labels := constant input (listBitEncoding K) (List.finRange v)
  let blocks := (retainedWordRow
    (finiteLabelOccurrenceBlockProgram v)).comp
      (enumerated.fanout labels)
  exact (flattenFramedList E).comp blocks

/-- The program lists, for each label in order, the indexed occurrences of that label in the
    incidence row. -/
@[simp] theorem finiteLabelGroupedOccurrencesProgram_run
    (v : ℕ) (incidence : List (Fin v)) :
    (finiteLabelGroupedOccurrencesProgram v).run incidence =
      ((List.finRange v).map fun label =>
        (incidence.mapIdx fun index value => (index, value)).filter
          (fun entry => decide (label = entry.2))).flatten := by
  simp [finiteLabelGroupedOccurrencesProgram]

private theorem mem_occurrenceBlock_label
    {v : ℕ} (entries : List (Occurrence v))
    (key : Fin v) (entry : Occurrence v)
    (h : entry ∈ entries.filter
      (fun item => decide (key = item.2))) :
    entry.2 = key := by
  have htest := (List.mem_filter.mp h).2
  have heq : key = entry.2 := of_decide_eq_true htest
  exact heq.symm

private theorem indexedIncidence_nodup
    (v : ℕ) (incidence : List (Fin v)) :
    (incidence.mapIdx fun index value => (index, value)).Nodup := by
  rw [List.mapIdx_eq_ofFn]
  apply List.nodup_ofFn_ofInjective
  intro first second heq
  apply Fin.ext
  exact congrArg Prod.fst heq

private theorem finiteLabelGroupedOccurrencesProgram_mem
    (v : ℕ) (incidence : List (Fin v))
    (entry : Occurrence v) :
    entry ∈ (finiteLabelGroupedOccurrencesProgram v).run incidence ↔
      entry ∈ incidence.mapIdx (fun index value => (index, value)) := by
  let indexed := incidence.mapIdx fun index value => (index, value)
  rw [finiteLabelGroupedOccurrencesProgram_run, List.mem_flatten]
  constructor
  · rintro ⟨block, hblock, hentry⟩
    obtain ⟨key, _, rfl⟩ := List.mem_map.mp hblock
    exact (List.mem_filter.mp hentry).1
  · intro hentry
    refine ⟨indexed.filter (fun item => decide (entry.2 = item.2)), ?_, ?_⟩
    · exact List.mem_map.mpr
        ⟨entry.2, List.mem_finRange _, rfl⟩
    · exact List.mem_filter.mpr ⟨hentry, by simp⟩

private theorem finiteLabelGroupedOccurrencesProgram_nodup
    (v : ℕ) (incidence : List (Fin v)) :
    ((finiteLabelGroupedOccurrencesProgram v).run incidence).Nodup := by
  let indexed := incidence.mapIdx fun index value => (index, value)
  rw [finiteLabelGroupedOccurrencesProgram_run, List.nodup_flatten]
  constructor
  · intro block hblock
    obtain ⟨key, _, rfl⟩ := List.mem_map.mp hblock
    exact (indexedIncidence_nodup v incidence).filter _
  · apply List.pairwise_map.mpr
    apply (List.sortedLT_finRange v).pairwise.imp
    intro first second hlt
    apply List.disjoint_left.mpr
    intro entry hfirst hsecond
    have hfirst' := mem_occurrenceBlock_label indexed first entry hfirst
    have hsecond' := mem_occurrenceBlock_label indexed second entry hsecond
    exact (ne_of_lt hlt) (hfirst'.symm.trans hsecond')

/-- Grouping preserves every indexed occurrence exactly once. In
particular, duplicate incidence labels remain distinct through their
physical positions. -/
theorem finiteLabelGroupedOccurrencesProgram_perm
    (v : ℕ) (incidence : List (Fin v)) :
    List.Perm
      ((finiteLabelGroupedOccurrencesProgram v).run incidence)
      (incidence.mapIdx fun index value => (index, value)) := by
  apply (List.perm_ext_iff_of_nodup
    (finiteLabelGroupedOccurrencesProgram_nodup v incidence)
    (indexedIncidence_nodup v incidence)).2
  intro entry
  exact finiteLabelGroupedOccurrencesProgram_mem v incidence entry

end SymPlGH.Complexity.Structured
