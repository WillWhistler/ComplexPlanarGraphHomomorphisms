module

public import SymPlGH.Complexity.Structured.UnaryRange
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListLength
public import SymPlGH.Complexity.Structured.RetainedFramedFilter
public import SymPlGH.Complexity.Structured.RetainedWordRow
public import SymPlGH.Complexity.Structured.ProductRouting
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion

/-!
# Source-paid active-label reindexing

An incidence row may omit some labels below its unary variable bound.
The machine prints the represented labels once in increasing order,
then rewrites each source occurrence as its position in that active
list. The resulting dense labels are suitable for the all-present
annular block construction. No scalar for omitted free variables is
attached by this module.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH

abbrev VariableLabelActiveReindex.N := natBitEncoding
open VariableLabelActiveReindex
abbrev VariableLabelActiveReindex.L := listBitEncoding N
abbrev VariableLabelActiveReindex.U := unaryNatBitEncoding
abbrev VariableLabelActiveReindex.I := prodBitEncoding L U

/-- Print exactly the represented labels below the unary input bound,
in increasing order. Out-of-range source labels are ignored by this
total program. -/
noncomputable def variableLabelActiveListProgram :
    Program (List ℕ × ℕ) (List ℕ) I L := by
  let sourceRow : Program (List ℕ × ℕ) (List ℕ) I L :=
    projectFirst L U
  let labels : Program (List ℕ × ℕ) (List ℕ) I L :=
    unaryRange.comp (projectSecond L U)
  let Q := prodBitEncoding I N
  let retained : Program ((List ℕ × ℕ) × ℕ)
      (List ℕ × ℕ) Q I := projectFirst I N
  let candidate : Program ((List ℕ × ℕ) × ℕ)
      ℕ Q N := projectSecond I N
  let row := sourceRow.comp retained
  let index := (firstIndexFramedList N).comp
    (candidate.fanout row)
  let size := (lengthFramedList N).comp row
  let predicate := lessThan.comp (index.fanout size)
  exact retainedFramedFilter I N labels predicate

/-- The program lists, in increasing order, the labels below the bound that occur in the incidence
    row. -/
@[simp] theorem variableLabelActiveListProgram_run
    (incidence : List ℕ) (bound : ℕ) :
    variableLabelActiveListProgram.run
        (incidence, bound) =
      (List.range bound).filter
        (fun label => decide (label ∈ incidence)) := by
  simp only [variableLabelActiveListProgram,
    retainedFramedFilter_run, unaryRange_run,
    Program.comp_run, projectFirst_run,
    projectSecond_run, Program.fanout_run,
    firstIndexFramedList_run, lengthFramedList_run,
    lessThan_run]
  congr 1
  funext label
  simp [List.idxOf_lt_length_iff]

/-- Relabel each original occurrence by its first position in the
active-label list. On a bounded row this is a dense label in
`0, ..., activeCount-1`; the total program returns the active-count
default for an out-of-range source label. -/
noncomputable def variableLabelActiveIncidenceProgram :
    Program (List ℕ × ℕ) (List ℕ) I L := by
  let sourceRow : Program (List ℕ × ℕ) (List ℕ) I L :=
    projectFirst L U
  let client : Program (List ℕ × ℕ) ℕ
      (prodBitEncoding L N) N :=
    (firstIndexFramedList N).comp (swapProduct L N)
  exact (retainedWordRow client).comp
    (variableLabelActiveListProgram.fanout sourceRow)

/-- The program rewrites each occurrence as the index of its label among the active labels. -/
@[simp] theorem variableLabelActiveIncidenceProgram_run
    (incidence : List ℕ) (bound : ℕ) :
    variableLabelActiveIncidenceProgram.run
        (incidence, bound) =
      incidence.map (fun label =>
        (variableLabelActiveListProgram.run
          (incidence, bound)).idxOf label) := by
  simp [variableLabelActiveIncidenceProgram]

/-- The active count is printed in unary by counting physical active
label frames. It is paid for by the source unary bound. -/
noncomputable def variableLabelActiveCountUnaryProgram :
    Program (List ℕ × ℕ) ℕ I U :=
  (framedListLengthUnary N).comp
    variableLabelActiveListProgram

/-- The program returns the number of active labels. -/
@[simp] theorem variableLabelActiveCountUnaryProgram_run
    (incidence : List ℕ) (bound : ℕ) :
    variableLabelActiveCountUnaryProgram.run
        (incidence, bound) =
      (variableLabelActiveListProgram.run
        (incidence, bound)).length :=
  rfl

/-- Source-paid packet containing the active labels, their dense
incidence row and the unary active count. -/
noncomputable def variableLabelActivePacketProgram :
    Program (List ℕ × ℕ)
      (List ℕ × (List ℕ × ℕ)) I
      (prodBitEncoding L (prodBitEncoding L U)) :=
  variableLabelActiveListProgram.fanout
    (variableLabelActiveIncidenceProgram.fanout
      variableLabelActiveCountUnaryProgram)

/-- The program returns the active labels, the reindexed incidence row and the active count. -/
@[simp] theorem variableLabelActivePacketProgram_run
    (incidence : List ℕ) (bound : ℕ) :
    variableLabelActivePacketProgram.run
        (incidence, bound) =
      (variableLabelActiveListProgram.run
          (incidence, bound),
        variableLabelActiveIncidenceProgram.run
          (incidence, bound),
        variableLabelActiveCountUnaryProgram.run
          (incidence, bound)) :=
  rfl

end SymPlGH.Complexity.Structured
