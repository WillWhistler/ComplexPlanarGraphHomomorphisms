module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithSizedTraceReplayProgram
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDensePivotTraceSolutionFold
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithColumnInverseReplayExact

/-!
# Exact fixed-prime-power dense Smith recovery

The paid trace fold, diagonal evaluator, and inverse replay recover
the original dense solution set. The carried zero seed supplies a
canonical width but is not assumed to encode the input solutions.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity.TM2ThreadedListFold

/-- The traced diagonal matrix retains the source's declared unary
width, including rectangular and zero-dimensional cases. -/
theorem densePivotTraceFoldProgram_width
    (p exponent : ℕ)
    (system : DenseSystemWord) (coset : CosetWord)
    (hp : p.Prime) (hexponent : 0 < exponent)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hcoset : CosetValid (p ^ exponent) coset)
    (hwidth : coset.1 = system.1) :
    ((densePivotTraceFoldProgram p exponent).run
      (system, coset)).1.2.1.1 = system.1 := by
  rw [densePivotTraceFoldProgram_matrix_eq p exponent
    system coset hp hexponent hvalid hcoset hwidth]
  rw [densePivotFoldProgram_run p exponent system coset
    hp hexponent hvalid hcoset hwidth]
  have h := densePivotFoldState_invariants p exponent
    (min system.1 system.2.length) system coset hp hexponent
      hvalid hcoset hwidth (le_refl _)
  exact h.2.2.2.1

/-- The original and diagonal matrices have a solution
simultaneously, by the printed bijective label transcript. -/
theorem densePivotTraceFoldProgram_exists_solution_iff
    (p exponent : ℕ)
    (system : DenseSystemWord) (coset : CosetWord)
    (hp : p.Prime) (hexponent : 0 < exponent)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hcoset : CosetValid (p ^ exponent) coset)
    (hwidth : coset.1 = system.1) :
    (∃ labels : List ℕ,
      DenseSystemSolution (p ^ exponent)
        ((densePivotTraceFoldProgram p exponent).run
          (system, coset)).1.2.1 labels) ↔
      ∃ labels : List ℕ,
        DenseSystemSolution (p ^ exponent) system labels := by
  let trace := (densePivotTraceFoldProgram p exponent).run
    (system, coset)
  have htraceWidth := densePivotTraceFoldProgram_width
    p exponent system coset hp hexponent hvalid hcoset hwidth
  have hentries := densePivotTraceFoldProgram_entries_valid
    p exponent system coset hp hexponent hvalid hcoset hwidth
  have hentriesCoset : ∀ entry ∈ trace.2,
      InverseColumnReplayEntryValid coset.1 entry := by
    intro entry hmem
    rw [hwidth]
    exact hentries entry hmem
  have htransport : ∀ labels : List ℕ,
      labels.length = coset.1 →
      (∀ value ∈ labels, value < p ^ exponent) →
      (DenseSystemSolution (p ^ exponent) trace.1.2.1
          labels ↔
        DenseSystemSolution (p ^ exponent) system
          (stateAfter
            (fun pair : List ℕ × DensePivotReplayEntry =>
              inverseColumnReplayLabelStep (p ^ exponent)
                pair.1 pair.2)
            labels trace.2)) := by
    intro labels hlength hbound
    exact densePivotTraceFoldProgram_solution_iff
      p exponent system coset hp hexponent hvalid hcoset
        hwidth labels (hlength.trans hwidth) hbound
  exact inverseColumnReplay_exists_solution_iff
    (p ^ exponent) trace.1.2.1 system coset trace.2
      hcoset (htraceWidth.trans hwidth.symm) hwidth
      hentriesCoset htransport

/-- The paid diagonal solve and inverse replay reject exactly the
unsatisfiable original dense systems. -/
theorem densePivotTraceDiagonalReplayProgram_none_iff
    (p exponent : ℕ) (hpositive : 0 < p ^ exponent)
    (system : DenseSystemWord) (seed : CosetWord)
    (hp : p.Prime) (hexponent : 0 < exponent)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hseed : CosetValid (p ^ exponent) seed)
    (hwidth : seed.1 = system.1) :
    (densePivotTraceDiagonalReplayProgram p exponent
      hpositive).run (system, seed) = none ↔
        ¬ ∃ labels : List ℕ,
          DenseSystemSolution (p ^ exponent) system labels := by
  let trace := (densePivotTraceFoldProgram p exponent).run
    (system, seed)
  have hmatrixEq := densePivotTraceFoldProgram_matrix_eq
    p exponent system seed hp hexponent hvalid hseed hwidth
  have hprofile := densePivotFoldProgram_diagonalProfile
    p exponent system seed hp hexponent hvalid hseed hwidth
  dsimp only at hprofile
  rw [← hmatrixEq] at hprofile
  have hdiag := denseDiagonalSolverProgram_none_iff_no_solution
    (p ^ exponent) hpositive trace.1.2.1
      hprofile.1 hprofile.2
  have hsolution := densePivotTraceFoldProgram_exists_solution_iff
    p exponent system seed hp hexponent hvalid hseed hwidth
  rw [densePivotTraceDiagonalReplayProgram_run]
  change ((denseDiagonalSolverProgram (p ^ exponent)
    hpositive).run trace.1.2.1).map
      (fun output => (inverseColumnReplaySourceFold
        (p ^ exponent)).run (output, trace.2)) = none ↔ _
  rw [Option.map_eq_none_iff]
  exact hdiag.trans (not_congr hsolution)

/-- A successful paid replay coset represents exactly the original
dense matrix's numeric solutions. -/
theorem densePivotTraceDiagonalReplayProgram_someExact
    (p exponent : ℕ) (hpositive : 0 < p ^ exponent)
    (system : DenseSystemWord) (seed output : CosetWord)
    (hp : p.Prime) (hexponent : 0 < exponent)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hseed : CosetValid (p ^ exponent) seed)
    (hwidth : seed.1 = system.1)
    (hrun : (densePivotTraceDiagonalReplayProgram p exponent
      hpositive).run (system, seed) = some output)
    (labels : List ℕ) :
    CosetContains (p ^ exponent) output labels ↔
      DenseSystemSolution (p ^ exponent) system labels := by
  let trace := (densePivotTraceFoldProgram p exponent).run
    (system, seed)
  have htraceWidth := densePivotTraceFoldProgram_width
    p exponent system seed hp hexponent hvalid hseed hwidth
  have hentries := densePivotTraceFoldProgram_entries_valid
    p exponent system seed hp hexponent hvalid hseed hwidth
  have hmatrixEq := densePivotTraceFoldProgram_matrix_eq
    p exponent system seed hp hexponent hvalid hseed hwidth
  have hprofile := densePivotFoldProgram_diagonalProfile
    p exponent system seed hp hexponent hvalid hseed hwidth
  dsimp only at hprofile
  rw [← hmatrixEq] at hprofile
  rw [densePivotTraceDiagonalReplayProgram_run] at hrun
  change ((denseDiagonalSolverProgram (p ^ exponent)
    hpositive).run trace.1.2.1).map
      (fun diagonal => (inverseColumnReplaySourceFold
        (p ^ exponent)).run (diagonal, trace.2)) =
          some output at hrun
  cases hdiag : (denseDiagonalSolverProgram
      (p ^ exponent) hpositive).run trace.1.2.1 with
  | none =>
      simp only [hdiag, Option.map_none] at hrun
      cases hrun
  | some diagonal =>
      simp only [hdiag, Option.map_some,
        Option.some.injEq] at hrun
      obtain ⟨hdiagonalWidth, hdiagonalValid⟩ :=
        denseDiagonalSolverProgram_someValid
          (p ^ exponent) hpositive trace.1.2.1
            diagonal hdiag
      have hentriesDiagonal : ∀ entry ∈ trace.2,
          InverseColumnReplayEntryValid diagonal.1 entry := by
        intro entry hmem
        rw [hdiagonalWidth, htraceWidth]
        exact hentries entry hmem
      have hdiagonalExact : ∀ word : List ℕ,
          CosetContains (p ^ exponent) diagonal word ↔
            DenseSystemSolution (p ^ exponent)
              trace.1.2.1 word := by
        intro word
        exact denseDiagonalSolverProgram_someExact
          (p ^ exponent) hpositive trace.1.2.1
            hprofile.1 hprofile.2 diagonal hdiag word
      have htransport : ∀ word : List ℕ,
          word.length = diagonal.1 →
          (∀ value ∈ word, value < p ^ exponent) →
          (DenseSystemSolution (p ^ exponent)
              trace.1.2.1 word ↔
            DenseSystemSolution (p ^ exponent) system
              (stateAfter
                (fun pair : List ℕ × DensePivotReplayEntry =>
                  inverseColumnReplayLabelStep (p ^ exponent)
                    pair.1 pair.2)
                word trace.2)) := by
        intro word hlength hbound
        exact densePivotTraceFoldProgram_solution_iff
          p exponent system seed hp hexponent hvalid hseed
            hwidth word
            (hlength.trans (hdiagonalWidth.trans htraceWidth))
            hbound
      have hexact := inverseColumnReplaySourceFold_exact_solution
        (p ^ exponent) trace.1.2.1 system diagonal
          trace.2 hdiagonalValid
          (hdiagonalWidth.trans htraceWidth)
          hentriesDiagonal hdiagonalExact htransport labels
      rw [← hrun]
      exact hexact

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
