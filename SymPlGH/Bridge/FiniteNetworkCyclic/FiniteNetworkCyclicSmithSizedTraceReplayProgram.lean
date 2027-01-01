module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDenseTraceReplayProgram
public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithSizedFoldDiagonalProgram

/-!
# Sparse-input prime-power Smith solver with inverse replay

The public sized sparse source is checked, normalized to dense form,
given a canonical zero seed, diagonalized with a recorded transcript,
solved in diagonal coordinates, and replayed to original coordinates.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

open SymPlGH.Complexity SymPlGH.Complexity.Structured

/-- A total standard-TM2 sparse client at a fixed prime power.
Malformed sources return `none`. -/
noncomputable def sizedPivotTraceDiagonalReplayProgram
    (p exponent : ℕ) (hpositive : 0 < p ^ exponent) :
    Program SystemWord (Option CosetWord)
      sizedSystemEncoding (optionBitEncoding cosetEncoding) := by
  let I := sizedSystemEncoding
  let O := optionBitEncoding cosetEncoding
  let valid : Program SystemWord Bool I boolBitEncoding :=
    cyclicSizedSystemValidProgram (p ^ exponent)
  let solved : Program SystemWord (Option CosetWord) I O :=
    (denseZeroSeedTraceDiagonalReplayProgram p exponent
      hpositive).comp (denseCyclicSystemProgram (p ^ exponent))
  let failed : Program SystemWord (Option CosetWord) I O :=
    constant I O none
  exact (selectByBool O).comp
    (valid.fanout (solved.fanout failed))

/-- The sized replay program runs the pivot trace replay on a valid system. -/
@[simp] theorem sizedPivotTraceDiagonalReplayProgram_run
    (p exponent : ℕ) (hpositive : 0 < p ^ exponent)
    (system : SystemWord) :
    (sizedPivotTraceDiagonalReplayProgram p exponent
      hpositive).run system =
      if (cyclicSizedSystemValidProgram (p ^ exponent)).run system
      then (denseZeroSeedTraceDiagonalReplayProgram p exponent
        hpositive).run (denseCyclicSystem (p ^ exponent) system)
      else none := by
  simp [sizedPivotTraceDiagonalReplayProgram]

/-- The physical source checker rejects malformed sparse systems. -/
theorem sizedPivotTraceDiagonalReplayProgram_invalid
    (p exponent : ℕ) (hpositive : 0 < p ^ exponent)
    (system : SystemWord)
    (hinvalid : ¬ SystemValid (p ^ exponent) system) :
    (sizedPivotTraceDiagonalReplayProgram p exponent
      hpositive).run system = none := by
  rw [sizedPivotTraceDiagonalReplayProgram_run]
  have hfalse :
      (cyclicSizedSystemValidProgram (p ^ exponent)).run
        system = false := by
    cases hcheck : (cyclicSizedSystemValidProgram
      (p ^ exponent)).run system with
    | false => rfl
    | true =>
      exact False.elim (hinvalid
        ((cyclicSizedSystemValidProgram_run_iff
          (p ^ exponent) system).1 hcheck))
  simp [hfalse]

/-- A valid sparse input runs exactly the normalized dense client. -/
theorem sizedPivotTraceDiagonalReplayProgram_validRun
    (p exponent : ℕ) (hpositive : 0 < p ^ exponent)
    (system : SystemWord)
    (hvalid : SystemValid (p ^ exponent) system) :
    (sizedPivotTraceDiagonalReplayProgram p exponent
      hpositive).run system =
      (denseZeroSeedTraceDiagonalReplayProgram p exponent
        hpositive).run (denseCyclicSystem (p ^ exponent) system) := by
  rw [sizedPivotTraceDiagonalReplayProgram_run]
  rw [(cyclicSizedSystemValidProgram_run_iff
    (p ^ exponent) system).2 hvalid]
  rfl

/-- Any successful sparse run produces a canonical coset at the
original declared width. -/
theorem sizedPivotTraceDiagonalReplayProgram_someValid
    (p exponent : ℕ) (hpositive : 0 < p ^ exponent)
    (system : SystemWord) (output : CosetWord)
    (hp : p.Prime) (hexponent : 0 < exponent)
    (hrun : (sizedPivotTraceDiagonalReplayProgram p exponent
      hpositive).run system = some output) :
    output.1 = system.1 ∧
      CosetValid (p ^ exponent) output := by
  have hvalid : SystemValid (p ^ exponent) system := by
    by_contra hinvalid
    rw [sizedPivotTraceDiagonalReplayProgram_invalid
      p exponent hpositive system hinvalid] at hrun
    cases hrun
  rw [sizedPivotTraceDiagonalReplayProgram_validRun
    p exponent hpositive system hvalid] at hrun
  have houtput := denseZeroSeedTraceDiagonalReplayProgram_someValid
    p exponent hpositive (denseCyclicSystem (p ^ exponent) system)
      output hp hexponent
      (denseCyclicSystem_valid (p ^ exponent) system hvalid) hrun
  simpa [denseCyclicSystem] using houtput

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
