module

public import SymPlGH.Problem.GraphMatrixPinned.GraphMatrixPinnedParallelEdgeProgram
public import SymPlGH.Problem.GraphMatrix.GraphMatrixPowerInterpolationPrograms
public import SymPlGH.Complexity.Structured.ProofErasedSubtype
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Source-paid parallel-edge query row with pins

The graph field supplies the same fixed-table degree bound and unary
copy schedule as the unpinned interpolator. Each query repeats all
graph edges while retaining the complete checked pin row.
-/

@[expose] public section

namespace SymPlGH.Problem.GraphMatrix

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev GraphMatrixPinnedPowerQueryRowProgram.U := unaryNatBitEncoding
open GraphMatrixPinnedPowerQueryRowProgram
abbrev GraphMatrixPinnedPowerQueryRowProgram.PinList := listBitEncoding rawGraphPinBitEncoding

/-- Read the graph field of a checked pinned source at zero extra
encoding cost. -/
noncomputable def pinnedGraphProjectGraphProgram (d : ℕ) :
    Program (PinnedGraphCode d) Code
      (pinnedGraphCodeBitEncoding d) bitEncoding :=
  (projectFirst bitEncoding PinList).restrictInput
    (predicate := RawPinnedGraphCode.Valid d)

/-- The projection program returns the graph of a pinned code. -/
@[simp] theorem pinnedGraphProjectGraphProgram_run
    {d : ℕ} (source : PinnedGraphCode d) :
    (pinnedGraphProjectGraphProgram d).run source =
      source.val.1 := rfl

/-- The source graph prints unary copy counts through its complete
old-edge degree bound. -/
noncomputable def pinnedExponentCopyScheduleProgram
    {d : ℕ} (E : Matrix (Fin d) (Fin d) ℕ) :
    Program (PinnedGraphCode d) (List ℕ)
      (pinnedGraphCodeBitEncoding d)
      (listBitEncoding U) :=
  (exponentGraphCopyScheduleProgram E).comp
    (pinnedGraphProjectGraphProgram d)

/-- The copy schedule lists all copy counts up to the number of edges times the maximal exponent. -/
@[simp] theorem pinnedExponentCopyScheduleProgram_run
    {d : ℕ} (E : Matrix (Fin d) (Fin d) ℕ)
    (source : PinnedGraphCode d) :
    (pinnedExponentCopyScheduleProgram E).run source =
      List.range
        ((edgesOfCode source.val.1).length * exponentTableMax E + 1) := by
  simp [pinnedExponentCopyScheduleProgram]

/-- Print every pinned parallel-edge query in degree order. -/
noncomputable def pinnedExponentQueryRowProgram
    {d : ℕ} (E : Matrix (Fin d) (Fin d) ℕ) :
    Program (PinnedGraphCode d) (List (PinnedGraphCode d))
      (pinnedGraphCodeBitEncoding d)
      (listBitEncoding (pinnedGraphCodeBitEncoding d)) :=
  (retainedWordRow (pinnedParallelEdgeProgram d)).comp
    ((Program.identity (pinnedGraphCodeBitEncoding d)).fanout
      (pinnedExponentCopyScheduleProgram E))

/-- The pinned query row program writes the parallel-edge queries of a pinned graph code for each
    exponent. -/
@[simp] theorem pinnedExponentQueryRowProgram_run
    {d : ℕ} (E : Matrix (Fin d) (Fin d) ℕ)
    (source : PinnedGraphCode d) :
    (pinnedExponentQueryRowProgram E).run source =
      List.ofFn (fun index : Fin
        ((edgesOfCode source.val.1).length * exponentTableMax E + 1) =>
          pinnedParallelEdgeCode source index.val) := by
  simp only [pinnedExponentQueryRowProgram,
    Program.comp_run, Program.fanout_run,
    Program.identity_run, retainedWordRow_run,
    pinnedExponentCopyScheduleProgram_run,
    pinnedParallelEdgeProgram_run]
  rw [List.ofFn_eq_map]
  rw [← List.map_coe_finRange_eq_range]
  simp only [List.map_map, Function.comp_def]

end SymPlGH.Problem.GraphMatrix
