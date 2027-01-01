module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithReplayKernelCountProgram
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicDiagonalCosetWord
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicDenseDiagonalSolverProgram
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseTraceReplayProgram
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseTraceReplayCorrect

/-!
# Costed dense Smith replay with the printed generator redundancy count

The diagonal coset and inverse-column transcript already occur inside
the physical Smith solver. This program retains them long enough to
read the diagonal generator count before replay, and returns that
count alongside the same final coset as the solver.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_finiteNetworkCyclicSmithDenseReplayCountProgram := natBitEncoding
abbrev NL_finiteNetworkCyclicSmithDenseReplayCountProgram := listBitEncoding N_finiteNetworkCyclicSmithDenseReplayCountProgram
abbrev Row_finiteNetworkCyclicSmithDenseReplayCountProgram := prodBitEncoding NL_finiteNetworkCyclicSmithDenseReplayCountProgram N_finiteNetworkCyclicSmithDenseReplayCountProgram
abbrev Rows_finiteNetworkCyclicSmithDenseReplayCountProgram := listBitEncoding Row_finiteNetworkCyclicSmithDenseReplayCountProgram
noncomputable abbrev FiniteNetworkCyclicSmithDenseReplayCountProgram.DenseEncoding :=
  prodBitEncoding unaryNatBitEncoding Rows_finiteNetworkCyclicSmithDenseReplayCountProgram
open FiniteNetworkCyclicSmithDenseReplayCountProgram
noncomputable abbrev FiniteNetworkCyclicSmithDenseReplayCountProgram.PairEncoding :=
  prodBitEncoding DenseEncoding cosetEncoding
noncomputable abbrev FiniteNetworkCyclicSmithDenseReplayCountProgram.StateEncoding :=
  prodBitEncoding N_finiteNetworkCyclicSmithDenseReplayCountProgram PairEncoding
abbrev FiniteNetworkCyclicSmithDenseReplayCountProgram.ControlEncoding :=
  prodBitEncoding (prodBitEncoding N_finiteNetworkCyclicSmithDenseReplayCountProgram N_finiteNetworkCyclicSmithDenseReplayCountProgram) N_finiteNetworkCyclicSmithDenseReplayCountProgram
abbrev FiniteNetworkCyclicSmithDenseReplayCountProgram.EntryEncoding :=
  prodBitEncoding boolBitEncoding ControlEncoding
abbrev FiniteNetworkCyclicSmithDenseReplayCountProgram.TranscriptEncoding := listBitEncoding EntryEncoding
private noncomputable abbrev TraceEncoding :=
  prodBitEncoding StateEncoding TranscriptEncoding
noncomputable abbrev CountedCosetEncoding :=
  prodBitEncoding cosetEncoding N_finiteNetworkCyclicSmithDenseReplayCountProgram

/-- The same dense trace, diagonal solve, and inverse replay as the
public Smith solver, with a source-paid diagonal redundancy count
retained alongside the final printed coset. -/
noncomputable def densePivotTraceDiagonalReplayCountProgram
    (p exponent : ℕ) (hpositive : 0 < p ^ exponent) :
    Program (DenseSystemWord × CosetWord)
      (Option (CosetWord × ℕ)) PairEncoding
        (optionBitEncoding CountedCosetEncoding) := by
  letI : NeZero (p ^ exponent) := ⟨Nat.ne_of_gt hpositive⟩
  let I := PairEncoding
  let O := optionBitEncoding CountedCosetEncoding
  let trace := densePivotTraceFoldProgram p exponent
  let state : Program _ (ℕ × (DenseSystemWord × CosetWord))
      I StateEncoding :=
    (projectFirst StateEncoding TranscriptEncoding).comp trace
  let pair : Program _ (DenseSystemWord × CosetWord)
      I PairEncoding :=
    (projectSecond N_finiteNetworkCyclicSmithDenseReplayCountProgram PairEncoding).comp state
  let matrix : Program _ DenseSystemWord I DenseEncoding :=
    (projectFirst DenseEncoding cosetEncoding).comp pair
  let solved : Program _ (Option CosetWord) I
      (optionBitEncoding cosetEncoding) :=
    (denseDiagonalSolverProgram (p ^ exponent) hpositive).comp matrix
  let entries : Program _ (List DensePivotReplayEntry) I
      TranscriptEncoding :=
    (projectSecond StateEncoding TranscriptEncoding).comp trace
  let diagonal : Program _ CosetWord I cosetEncoding :=
    (optionGetD cosetEncoding (0, ([], []))).comp solved
  let replayInput : Program _
      (CosetWord × List DensePivotReplayEntry) I
      (prodBitEncoding cosetEncoding TranscriptEncoding) :=
    diagonal.fanout entries
  let replayed : Program _ CosetWord I cosetEncoding :=
    (inverseColumnReplaySourceFold (p ^ exponent)).comp replayInput
  let count : Program _ ℕ I N_finiteNetworkCyclicSmithDenseReplayCountProgram :=
    (preReplayDiagonalKernelCountProgram (p ^ exponent)).comp
      replayInput
  let present : Program _ (Option (CosetWord × ℕ)) I O :=
    (optionSome CountedCosetEncoding).comp (replayed.fanout count)
  let absent : Program _ (Option (CosetWord × ℕ)) I O :=
    constant I O none
  exact (selectByBool O).comp
    (((optionIsSome cosetEncoding).comp solved).fanout
      (present.fanout absent))

/-- The replay count program solves the diagonal system of the pivot trace and replays the column
    operations on the result. -/
@[simp] theorem densePivotTraceDiagonalReplayCountProgram_run
    (p exponent : ℕ) (hpositive : 0 < p ^ exponent)
    (system : DenseSystemWord) (initialCoset : CosetWord) :
    letI : NeZero (p ^ exponent) := ⟨Nat.ne_of_gt hpositive⟩
    let trace := (densePivotTraceFoldProgram p exponent).run
      (system, initialCoset)
    (densePivotTraceDiagonalReplayCountProgram p exponent
      hpositive).run (system, initialCoset) =
      ((denseDiagonalSolverProgram (p ^ exponent) hpositive).run
        trace.1.2.1).map
        (fun diagonal =>
          ((inverseColumnReplaySourceFold (p ^ exponent)).run
              (diagonal, trace.2),
            (preReplayDiagonalKernelCountProgram (p ^ exponent)).run
              (diagonal, trace.2))) := by
  let : NeZero (p ^ exponent) := ⟨Nat.ne_of_gt hpositive⟩
  simp [densePivotTraceDiagonalReplayCountProgram]
  cases htail : denseDiagonalZeroTailProgram.run
      ((densePivotTraceFoldProgram p exponent).run
        (system, initialCoset)).1.2.1 with
  | false => simp
  | true =>
    cases hlookup : diagonalScalarLookupWord (p ^ exponent)
        hpositive (denseDiagonalEquations (p ^ exponent) hpositive
          ((densePivotTraceFoldProgram p exponent).run
            (system, initialCoset)).1.2.1) with
    | none => simp
    | some diagonal => simp

/-- Source-paid zero-seed version used by the public fixed-prime-power
dense Smith solver. -/
noncomputable def denseZeroSeedTraceDiagonalReplayCountProgram
    (p exponent : ℕ) (hpositive : 0 < p ^ exponent) :
    Program DenseSystemWord (Option (CosetWord × ℕ))
      DenseEncoding (optionBitEncoding CountedCosetEncoding) := by
  let input : Program DenseSystemWord DenseSystemWord
      DenseEncoding DenseEncoding := Program.identity DenseEncoding
  exact (densePivotTraceDiagonalReplayCountProgram p exponent
    hpositive).comp (input.fanout denseZeroSeedCosetProgram)

/-- The zero-seed replay count program runs the trace replay from the zero seed. -/
@[simp] theorem denseZeroSeedTraceDiagonalReplayCountProgram_run
    (p exponent : ℕ) (hpositive : 0 < p ^ exponent)
    (system : DenseSystemWord) :
    (denseZeroSeedTraceDiagonalReplayCountProgram p exponent
      hpositive).run system =
      (densePivotTraceDiagonalReplayCountProgram p exponent
        hpositive).run
          (system, (system.1,
            (List.replicate system.1 0, []))) := by
  simp [denseZeroSeedTraceDiagonalReplayCountProgram]

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
