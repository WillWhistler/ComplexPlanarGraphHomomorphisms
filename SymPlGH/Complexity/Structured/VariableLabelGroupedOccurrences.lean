module

public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.RetainedFramedFilter
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Complexity.Structured.Natural
public import Mathlib.Data.List.Sort

/-!
# Uniform grouping of input-dependent numeric incidence labels

The label bound is a unary input field, so one standard TM2 serves all
finite widths. The machine enumerates physical occurrence frames, scans
them for each bounded label, and concatenates the blocks. The source
incidence labels themselves use canonical binary naturals.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH

abbrev VariableLabelGroupedOccurrences.N := natBitEncoding
open VariableLabelGroupedOccurrences
abbrev VariableLabelGroupedOccurrences.E := prodBitEncoding N N
abbrev VariableLabelGroupedOccurrences.L := listBitEncoding E
abbrev VariableLabelGroupedOccurrences.I :=
  prodBitEncoding (listBitEncoding N) unaryNatBitEncoding

/-- Filter indexed occurrences for a requested binary label. The
complete indexed row is retained as physical input to the scan. -/
noncomputable def variableLabelOccurrenceBlockProgram :
    Program (List (ℕ × ℕ) × ℕ) (List (ℕ × ℕ))
      (prodBitEncoding L N) L := by
  let R := prodBitEncoding L N
  let Q := prodBitEncoding R E
  let source : Program (List (ℕ × ℕ) × ℕ)
      (List (ℕ × ℕ)) R L := projectFirst L N
  let key : Program ((List (ℕ × ℕ) × ℕ) × (ℕ × ℕ))
      ℕ Q N :=
    (projectSecond L N).comp (projectFirst R E)
  let label : Program ((List (ℕ × ℕ) × ℕ) × (ℕ × ℕ))
      ℕ Q N :=
    (projectSecond N N).comp (projectSecond R E)
  let predicate := equal.comp (key.fanout label)
  exact retainedFramedFilter R E source predicate

/-- The program keeps the occurrences of the given label. -/
@[simp] theorem variableLabelOccurrenceBlockProgram_run
    (entries : List (ℕ × ℕ)) (label : ℕ) :
    variableLabelOccurrenceBlockProgram.run (entries, label) =
      entries.filter (fun entry => decide (label = entry.2)) := by
  simp [variableLabelOccurrenceBlockProgram]

/-- One uniform standard-TM2 program groups all physical occurrences
by every label below the input-dependent unary bound. On out-of-range
labels the total machine drops those entries; the exact-permutation
theorems below retain their explicit range hypothesis. -/
noncomputable def variableLabelGroupedOccurrencesProgram :
    Program (List ℕ × ℕ) (List (ℕ × ℕ)) I L := by
  let source : Program (List ℕ × ℕ) (List ℕ)
      I (listBitEncoding N) :=
    projectFirst (listBitEncoding N) unaryNatBitEncoding
  let bound : Program (List ℕ × ℕ) ℕ
      I unaryNatBitEncoding :=
    projectSecond (listBitEncoding N) unaryNatBitEncoding
  let indexed := (enumerateFramedList N).comp source
  let labels := unaryRange.comp bound
  let blocks := (retainedWordRow
    variableLabelOccurrenceBlockProgram).comp
      (indexed.fanout labels)
  exact (flattenFramedList E).comp blocks

/-- The program lists, label by label below the bound, the indexed occurrences of each label in the
    incidence row. -/
@[simp] theorem variableLabelGroupedOccurrencesProgram_run
    (incidence : List ℕ) (bound : ℕ) :
    variableLabelGroupedOccurrencesProgram.run
        (incidence, bound) =
      ((List.range bound).map fun label =>
        (incidence.mapIdx fun index value => (index, value)).filter
          (fun entry => decide (label = entry.2))).flatten := by
  simp [variableLabelGroupedOccurrencesProgram]

end SymPlGH.Complexity.Structured
