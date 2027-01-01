module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDensePivotTraceSize
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseZeroSeed
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithColumnInverseReplayFold
public import SymPlGH.Complexity.Structured.Option
public import SymPlGH.Complexity.Structured.OptionSome
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.Conditional

/-!
# Costed Smith diagonal solve followed by inverse replay

The trace fold prints the diagonal matrix and reverse column
controls. The diagonal solver may return `none`; on success the
source-paid replay applies those controls to its printed coset.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev N_finiteNetworkCyclicSmithDenseTraceReplayProgram := natBitEncoding
abbrev NL_finiteNetworkCyclicSmithDenseTraceReplayProgram := listBitEncoding N_finiteNetworkCyclicSmithDenseTraceReplayProgram
abbrev Row_finiteNetworkCyclicSmithDenseTraceReplayProgram := prodBitEncoding NL_finiteNetworkCyclicSmithDenseTraceReplayProgram N_finiteNetworkCyclicSmithDenseTraceReplayProgram
abbrev Rows_finiteNetworkCyclicSmithDenseTraceReplayProgram := listBitEncoding Row_finiteNetworkCyclicSmithDenseTraceReplayProgram
noncomputable abbrev FiniteNetworkCyclicSmithDenseTraceReplayProgram.DenseEncoding :=
  prodBitEncoding unaryNatBitEncoding Rows_finiteNetworkCyclicSmithDenseTraceReplayProgram
open FiniteNetworkCyclicSmithDenseTraceReplayProgram
noncomputable abbrev FiniteNetworkCyclicSmithDenseTraceReplayProgram.PairEncoding :=
  prodBitEncoding DenseEncoding cosetEncoding
noncomputable abbrev FiniteNetworkCyclicSmithDenseTraceReplayProgram.StateEncoding :=
  prodBitEncoding N_finiteNetworkCyclicSmithDenseTraceReplayProgram PairEncoding
abbrev FiniteNetworkCyclicSmithDenseTraceReplayProgram.ControlEncoding :=
  prodBitEncoding (prodBitEncoding N_finiteNetworkCyclicSmithDenseTraceReplayProgram N_finiteNetworkCyclicSmithDenseTraceReplayProgram) N_finiteNetworkCyclicSmithDenseTraceReplayProgram
abbrev FiniteNetworkCyclicSmithDenseTraceReplayProgram.EntryEncoding :=
  prodBitEncoding boolBitEncoding ControlEncoding
abbrev FiniteNetworkCyclicSmithDenseTraceReplayProgram.TranscriptEncoding := listBitEncoding EntryEncoding
private noncomputable abbrev TraceEncoding :=
  prodBitEncoding StateEncoding TranscriptEncoding
noncomputable abbrev OptionalTranscriptEncoding :=
  prodBitEncoding (optionBitEncoding cosetEncoding)
    TranscriptEncoding

/-- Apply a supplied inverse transcript only when the diagonal
solver supplied a coset. The absent branch prints `none`. -/
noncomputable def inverseColumnReplayOptionalTranscriptProgram
    (modulus : ℕ) :
    Program (Option CosetWord × List DensePivotReplayEntry)
      (Option CosetWord) OptionalTranscriptEncoding
      (optionBitEncoding cosetEncoding) := by
  let I := OptionalTranscriptEncoding
  let O := optionBitEncoding cosetEncoding
  let optional : Program _ (Option CosetWord) I
      (optionBitEncoding cosetEncoding) :=
    projectFirst (optionBitEncoding cosetEncoding)
      TranscriptEncoding
  let transcript : Program _ (List DensePivotReplayEntry) I
      TranscriptEncoding :=
    projectSecond (optionBitEncoding cosetEncoding)
      TranscriptEncoding
  let presentCoset : Program _ CosetWord I cosetEncoding :=
    (optionGetD cosetEncoding (0, ([], []))).comp optional
  let replayed : Program _ CosetWord I cosetEncoding :=
    (inverseColumnReplaySourceFold modulus).comp
      (presentCoset.fanout transcript)
  let present : Program _ (Option CosetWord) I O :=
    (optionSome cosetEncoding).comp replayed
  let absent : Program _ (Option CosetWord) I O :=
    constant I O none
  exact (selectByBool O).comp
    (((optionIsSome cosetEncoding).comp optional).fanout
      (present.fanout absent))

/-- The optional replay program applies the inverse column replay to the coset when it is present
    and returns `none` otherwise. -/
@[simp] theorem inverseColumnReplayOptionalTranscriptProgram_run
    (modulus : ℕ) (optional : Option CosetWord)
    (entries : List DensePivotReplayEntry) :
    (inverseColumnReplayOptionalTranscriptProgram modulus).run
      (optional, entries) =
      optional.map (fun coset =>
        (inverseColumnReplaySourceFold modulus).run
          (coset, entries)) := by
  cases optional <;>
    simp [inverseColumnReplayOptionalTranscriptProgram]

/-- The complete physical prime-power matrix solver: fold the
matrix with a trace, solve its diagonal form, and replay the inverse
column controls on the resulting canonical coset. -/
noncomputable def densePivotTraceDiagonalReplayProgram
    (p exponent : ℕ) (hpositive : 0 < p ^ exponent) :
    Program (DenseSystemWord × CosetWord) (Option CosetWord)
      PairEncoding (optionBitEncoding cosetEncoding) := by
  let trace := densePivotTraceFoldProgram p exponent
  let state : Program _ (ℕ × (DenseSystemWord × CosetWord))
      PairEncoding StateEncoding :=
    (projectFirst StateEncoding TranscriptEncoding).comp trace
  let pair : Program _ (DenseSystemWord × CosetWord)
      PairEncoding PairEncoding :=
    (projectSecond N_finiteNetworkCyclicSmithDenseTraceReplayProgram PairEncoding).comp state
  let matrix : Program _ DenseSystemWord
      PairEncoding DenseEncoding :=
    (projectFirst DenseEncoding cosetEncoding).comp pair
  let solved : Program _ (Option CosetWord)
      PairEncoding (optionBitEncoding cosetEncoding) :=
    (denseDiagonalSolverProgram (p ^ exponent) hpositive).comp
      matrix
  let entries : Program _ (List DensePivotReplayEntry)
      PairEncoding TranscriptEncoding :=
    (projectSecond StateEncoding TranscriptEncoding).comp trace
  exact (inverseColumnReplayOptionalTranscriptProgram
    (p ^ exponent)).comp (solved.fanout entries)

/-- The diagonal replay program solves the diagonal system left by the pivot trace fold modulo `p ^
    exponent` and, when a coset solution exists, replays the trace's inverse column operations on
    it. -/
@[simp] theorem densePivotTraceDiagonalReplayProgram_run
    (p exponent : ℕ) (hpositive : 0 < p ^ exponent)
    (system : DenseSystemWord) (initialCoset : CosetWord) :
    let trace := (densePivotTraceFoldProgram p exponent).run
      (system, initialCoset)
    (densePivotTraceDiagonalReplayProgram p exponent
      hpositive).run (system, initialCoset) =
      ((denseDiagonalSolverProgram (p ^ exponent) hpositive).run
        trace.1.2.1).map
        (fun coset => (inverseColumnReplaySourceFold
          (p ^ exponent)).run (coset, trace.2)) := by
  simp [densePivotTraceDiagonalReplayProgram]

/-- Build the paid same-width zero seed from the physical dense
input before the traced diagonalization and inverse replay. -/
noncomputable def denseZeroSeedTraceDiagonalReplayProgram
    (p exponent : ℕ) (hpositive : 0 < p ^ exponent) :
    Program DenseSystemWord (Option CosetWord)
      DenseEncoding (optionBitEncoding cosetEncoding) := by
  let input : Program _ DenseSystemWord
      DenseEncoding DenseEncoding :=
    Program.identity DenseEncoding
  exact (densePivotTraceDiagonalReplayProgram p exponent
    hpositive).comp (input.fanout denseZeroSeedCosetProgram)

/-- The zero-seed replay program is the diagonal replay program started from the zero coset of the
    system's width. -/
@[simp] theorem denseZeroSeedTraceDiagonalReplayProgram_run
    (p exponent : ℕ) (hpositive : 0 < p ^ exponent)
    (system : DenseSystemWord) :
    (denseZeroSeedTraceDiagonalReplayProgram p exponent
      hpositive).run system =
      (densePivotTraceDiagonalReplayProgram p exponent
        hpositive).run
          (system, (system.1,
            (List.replicate system.1 0, []))) := by
  simp [denseZeroSeedTraceDiagonalReplayProgram]

/-- A successful zero-seed trace, diagonal solve, and replay prints
a canonical coset at the original dense width. -/
theorem denseZeroSeedTraceDiagonalReplayProgram_someValid
    (p exponent : ℕ) (hpositive : 0 < p ^ exponent)
    (system : DenseSystemWord) (output : CosetWord)
    (hp : p.Prime) (hexponent : 0 < exponent)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hrun : (denseZeroSeedTraceDiagonalReplayProgram p exponent
      hpositive).run system = some output) :
    output.1 = system.1 ∧
      CosetValid (p ^ exponent) output := by
  let seed : CosetWord :=
    (system.1, (List.replicate system.1 0, []))
  have hseed : CosetValid (p ^ exponent) seed := by
    simpa [seed, denseZeroSeedCosetProgram_run] using
      (denseZeroSeedCosetProgram_valid
        (p ^ exponent) system hpositive).2
  let trace := (densePivotTraceFoldProgram p exponent).run
    (system, seed)
  have hmatrix := densePivotTraceFoldProgram_matrix_eq
    p exponent system seed hp hexponent hvalid hseed rfl
  have hentries := densePivotTraceFoldProgram_entries_valid
    p exponent system seed hp hexponent hvalid hseed rfl
  rw [denseZeroSeedTraceDiagonalReplayProgram_run,
    densePivotTraceDiagonalReplayProgram_run] at hrun
  change ((denseDiagonalSolverProgram (p ^ exponent)
    hpositive).run trace.1.2.1).map
      (fun coset => (inverseColumnReplaySourceFold
        (p ^ exponent)).run (coset, trace.2)) =
      some output at hrun
  cases hdiag : (denseDiagonalSolverProgram
      (p ^ exponent) hpositive).run trace.1.2.1 with
  | none =>
      simp only [hdiag, Option.map_none] at hrun
      cases hrun
  | some diagonal =>
      simp only [hdiag, Option.map_some, Option.some.injEq] at hrun
      have hdiagRun :
          (denseZeroSeedFoldDiagonalSolverProgram p exponent
            hpositive).run system = some diagonal := by
        rw [denseZeroSeedFoldDiagonalSolverProgram_run,
          densePivotFoldDiagonalSolverProgram_run]
        rw [← hmatrix]
        exact hdiag
      obtain ⟨hdiagWidth, hdiagValid⟩ :=
        denseZeroSeedFoldDiagonalSolverProgram_someValid
          p exponent hpositive system diagonal hp hexponent
            hvalid hdiagRun
      have hentriesDiagonal : ∀ entry ∈ trace.2,
          InverseColumnReplayEntryValid diagonal.1 entry := by
        intro entry hmem
        rw [hdiagWidth]
        exact hentries entry hmem
      have hreplay := inverseColumnReplaySourceFold_valid
        (p ^ exponent) diagonal trace.2 hdiagValid
          hentriesDiagonal
      rw [← hrun]
      exact ⟨hreplay.2.trans hdiagWidth, hreplay.1⟩

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
