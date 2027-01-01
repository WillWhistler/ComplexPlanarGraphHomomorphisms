module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDensePivotTraceSolutionStep
public import SymPlGH.Complexity.Structured.CappedThreadFold
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget

/-!
# Physical rectangular Smith fold with inverse transcript

The source packet pays for a unary cap and the rectangular pivot
schedule. The costed fold carries the exact matrix/coset client and
the reverse-ordered column controls when its canonical states fit
the cap.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev N_finiteNetworkCyclicSmithDensePivotTraceFoldProgram := natBitEncoding
abbrev NL_finiteNetworkCyclicSmithDensePivotTraceFoldProgram := listBitEncoding N_finiteNetworkCyclicSmithDensePivotTraceFoldProgram
abbrev Row_finiteNetworkCyclicSmithDensePivotTraceFoldProgram := prodBitEncoding NL_finiteNetworkCyclicSmithDensePivotTraceFoldProgram N_finiteNetworkCyclicSmithDensePivotTraceFoldProgram
abbrev Rows_finiteNetworkCyclicSmithDensePivotTraceFoldProgram := listBitEncoding Row_finiteNetworkCyclicSmithDensePivotTraceFoldProgram
noncomputable abbrev FiniteNetworkCyclicSmithDensePivotTraceFoldProgram.DenseEncoding :=
  prodBitEncoding unaryNatBitEncoding Rows_finiteNetworkCyclicSmithDensePivotTraceFoldProgram
open FiniteNetworkCyclicSmithDensePivotTraceFoldProgram
noncomputable abbrev FiniteNetworkCyclicSmithDensePivotTraceFoldProgram.PairEncoding :=
  prodBitEncoding DenseEncoding cosetEncoding
noncomputable abbrev FiniteNetworkCyclicSmithDensePivotTraceFoldProgram.StateEncoding :=
  prodBitEncoding N_finiteNetworkCyclicSmithDensePivotTraceFoldProgram PairEncoding
abbrev FiniteNetworkCyclicSmithDensePivotTraceFoldProgram.ControlEncoding :=
  prodBitEncoding (prodBitEncoding N_finiteNetworkCyclicSmithDensePivotTraceFoldProgram N_finiteNetworkCyclicSmithDensePivotTraceFoldProgram) N_finiteNetworkCyclicSmithDensePivotTraceFoldProgram
abbrev FiniteNetworkCyclicSmithDensePivotTraceFoldProgram.EntryEncoding :=
  prodBitEncoding boolBitEncoding ControlEncoding
abbrev FiniteNetworkCyclicSmithDensePivotTraceFoldProgram.TranscriptEncoding := listBitEncoding EntryEncoding
noncomputable abbrev FiniteNetworkCyclicSmithDensePivotTraceFoldProgram.TraceEncoding :=
  prodBitEncoding StateEncoding TranscriptEncoding

/-- A source-relative polynomial unary cap for the extended pivot
state, including its physically printed controls. -/
noncomputable def densePivotTraceSourceCapProgram
    (p exponent : ℕ) :
    Program (DenseSystemWord × CosetWord) ℕ
      PairEncoding unaryNatBitEncoding :=
  physicalMonomialBudget PairEncoding
    (1048576 * (N_finiteNetworkCyclicSmithDensePivotTraceFoldProgram.size (p ^ exponent) + 2)) 6

/-- The pivot trace source cap program returns the cap `1048576 * (size of p ^ exponent + 2) *
    (input size + 1) ^ 6`. -/
@[simp] theorem densePivotTraceSourceCapProgram_run
    (p exponent : ℕ)
    (system : DenseSystemWord) (coset : CosetWord) :
    (densePivotTraceSourceCapProgram p exponent).run
      (system, coset) =
      1048576 * (N_finiteNetworkCyclicSmithDensePivotTraceFoldProgram.size (p ^ exponent) + 2) *
        (PairEncoding.size (system, coset) + 1) ^ 6 := by
  simp [densePivotTraceSourceCapProgram]

/-- A standard-TM2 fold prints a diagonal-coordinate matrix/coset
state and the reverse-ordered inverse controls. -/
noncomputable def densePivotTraceFoldProgram
    (p exponent : ℕ) :
    Program (DenseSystemWord × CosetWord)
      ((ℕ × (DenseSystemWord × CosetWord)) ×
        List DensePivotReplayEntry)
      PairEncoding TraceEncoding := by
  let source : Program _ (DenseSystemWord × CosetWord)
      PairEncoding PairEncoding := Program.identity PairEncoding
  let system : Program _ DenseSystemWord
      PairEncoding DenseEncoding :=
    (projectFirst DenseEncoding cosetEncoding).comp source
  let zero : Program _ ℕ PairEncoding N_finiteNetworkCyclicSmithDensePivotTraceFoldProgram :=
    constant PairEncoding N_finiteNetworkCyclicSmithDensePivotTraceFoldProgram 0
  let empty : Program _ (List DensePivotReplayEntry)
      PairEncoding TranscriptEncoding :=
    constant PairEncoding TranscriptEncoding []
  let initial : Program _
      ((ℕ × (DenseSystemWord × CosetWord)) ×
        List DensePivotReplayEntry)
      PairEncoding TraceEncoding :=
    (zero.fanout source).fanout empty
  let cap : Program _ ℕ PairEncoding unaryNatBitEncoding :=
    densePivotTraceSourceCapProgram p exponent
  let schedule : Program _ (List ℕ) PairEncoding NL_finiteNetworkCyclicSmithDensePivotTraceFoldProgram :=
    densePivotScheduleProgram.comp system
  let folded : Program _ (ℕ ×
      ((ℕ × (DenseSystemWord × CosetWord)) ×
        List DensePivotReplayEntry))
      PairEncoding (cappedThreadStateEncoding TraceEncoding) :=
    (cappedThreadFold TraceEncoding N_finiteNetworkCyclicSmithDensePivotTraceFoldProgram
      (densePivotTraceClientProgram p exponent)
      ((0, ((0, []), (0, ([], [])))), [])).comp
        ((cap.fanout initial).fanout schedule)
  exact (projectSecond unaryNatBitEncoding TraceEncoding).comp
    folded

/-- The exact ordinary transcript fold is printed whenever every
prefix of the physical schedule fits the source-generated cap. -/
theorem densePivotTraceFoldProgram_exact
    (p exponent : ℕ)
    (system : DenseSystemWord) (coset : CosetWord)
    (hprefix : ∀ consumed remaining,
      densePivotScheduleProgram.run system =
        consumed ++ remaining →
      TraceEncoding.size
        (stateAfter (densePivotTraceClientProgram p exponent).run
          ((0, (system, coset)), []) consumed) ≤
        (densePivotTraceSourceCapProgram p exponent).run
          (system, coset)) :
    (densePivotTraceFoldProgram p exponent).run
        (system, coset) =
      stateAfter (densePivotTraceClientProgram p exponent).run
        ((0, (system, coset)), [])
          (List.range (min system.1 system.2.length)) := by
  change ((cappedThreadFold TraceEncoding N_finiteNetworkCyclicSmithDensePivotTraceFoldProgram
      (densePivotTraceClientProgram p exponent)
      ((0, ((0, []), (0, ([], [])))), [])).run
        (((densePivotTraceSourceCapProgram p exponent).run
          (system, coset), ((0, (system, coset)), [])),
          densePivotScheduleProgram.run system)).2 = _
  rw [cappedThreadFold_run_of_prefixBound TraceEncoding N_finiteNetworkCyclicSmithDensePivotTraceFoldProgram
    (densePivotTraceClientProgram p exponent)
    ((0, ((0, []), (0, ([], [])))), [])
    ((0, (system, coset)), [])
    ((densePivotTraceSourceCapProgram p exponent).run
      (system, coset))
    (densePivotScheduleProgram.run system) hprefix]
  rw [densePivotScheduleProgram_run]
  simp only [foldWords_eq_stateAfter]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
