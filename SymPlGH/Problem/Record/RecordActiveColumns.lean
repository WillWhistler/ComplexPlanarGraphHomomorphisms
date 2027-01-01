module

public import SymPlGH.Problem.Record.RecordOccurrenceLabels
public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.RetainedFramedFilter
public import Mathlib.Data.List.Sort

/-!
# Active logical columns keep their original relative order
-/

@[expose] public section

noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option autoImplicit false

namespace SymPlGH.Record

open SymPlGH SymPlGH.Complexity.Structured

variable {LabelSort : Type} {n d : ℕ} (sortBits : BitEncoding LabelSort)

private abbrev Indices := listBitEncoding natBitEncoding
local notation "Profile" => listBitEncoding (optionBitEncoding sortBits)

def markedPosition (p : List (Option LabelSort)) (i : ℕ) : Bool := (p[i]?.getD none).isSome

/-- List the original active coordinates in their physical order. -/
def recordActiveColumns (p : List (Option LabelSort)) : List ℕ :=
  (List.range p.length).filter (markedPosition p)

variable (p : Fin n → Option LabelSort)

local notation "Columns" => recordActiveColumns (List.ofFn p)
local notation "Count" => (Columns).length

theorem recordActiveColumns_inRange (i : ℕ) (found : i ∈ Columns) : i < n := by
  rw [recordActiveColumns,List.mem_filter,List.length_ofFn] at found
  exact List.mem_range.mp found.1

/-- Read a dense active coordinate as its original full-record
position, with a strict order embedding for prefix witnesses. -/
def recordActiveColumnOrder : Fin Count ↪o Fin n := by
  let chosen (i : Fin Count) : Fin n :=
    ⟨(Columns).get i,recordActiveColumns_inRange p _ (List.get_mem _ i)⟩
  refine OrderEmbedding.ofStrictMono chosen ?_
  have sorted : (Columns).SortedLT :=
    ((List.sortedLT_range _).pairwise.filter (markedPosition (List.ofFn p))).sortedLT
  exact fun i j before => sorted.strictMono_get before

/-- Fill the original address space from a dense active assignment. -/
def inflateRecordActiveAssignment (fallback : Fin d) (tags : Fin Count → Fin d) (i : Fin n) : Fin d :=
  let j := (Columns).idxOf i.val
  if fits : j < Count then tags ⟨j,fits⟩ else fallback

variable (fallback : Fin d)

local notation "Labels" => listBitEncoding (finBitEncoding d)

end SymPlGH.Record
