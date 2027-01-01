module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithDensePivotFoldClient

/-!
# Structural invariants of the rectangular Smith pivot fold

Each physically scheduled index is below both matrix dimensions.
The successful branch clears one pivot row and column; the absent
pivot branch certifies the whole active block zero. Both advance the
processed diagonal prefix while preserving canonical dimensions.
-/

@[expose] public section

namespace SymPlGH.Bridge.FiniteNetworkCyclicSmith

/-- A single framed fold entry advances the rectangular Smith
invariants by one while retaining the original width and row count. -/
theorem densePivotFoldClientProgram_invariants
    (p exponent start entry : ℕ)
    (system : DenseSystemWord) (coset : CosetWord)
    (hp : p.Prime) (hexponent : 0 < exponent)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hcoset : CosetValid (p ^ exponent) coset)
    (hwidth : coset.1 = system.1)
    (hinside : start < min system.1 system.2.length)
    (hseparated : DenseProcessedBlockSeparated start system)
    (hprefix : DenseDiagonalPrefix start system) :
    let result := (densePivotFoldClientProgram p exponent).run
      ((start, (system, coset)), entry)
    result.1 = start + 1 ∧
      DenseSystemValid (p ^ exponent) result.2.1 ∧
      CosetValid (p ^ exponent) result.2.2 ∧
      result.2.1.1 = system.1 ∧
      result.2.1.2.length = system.2.length ∧
      result.2.2.1 = result.2.1.1 ∧
      DenseProcessedBlockSeparated (start + 1) result.2.1 ∧
      DenseDiagonalPrefix (start + 1) result.2.1 := by
  have hstartColumn : start < system.1 := by omega
  have hstartRow : start < system.2.length := by omega
  rw [densePivotFoldClientProgram_run]
  by_cases hfound : ((densePivotSelectProgram p exponent).run
      (start, system)).1 < exponent
  · have hadvance := densePivotStepProgram_success_advance
      p exponent start system coset hp hvalid hcoset hwidth
        hfound hseparated hprefix
    dsimp only at hadvance
    exact ⟨rfl, hadvance⟩
  · have hno := densePivotStepProgram_no_pivot_advance
      p exponent start system coset hp hexponent hvalid
        hstartRow hstartColumn hfound hseparated hprefix
    dsimp only at hno
    have hcut : DenseProcessedBlockSeparated (start + 1)
        system := by
      simpa only [hno.1] using hno.2.1
    have hnextPrefix : DenseDiagonalPrefix (start + 1)
        system := by
      simpa only [hno.1] using hno.2.2
    rw [hno.1]
    exact ⟨rfl, hvalid, hcoset, rfl, rfl, hwidth,
      hcut, hnextPrefix⟩

/-- The ordinary mathematical fold of the paid client across the
first `count` physical positions. -/
noncomputable def densePivotFoldState
    (p exponent count : ℕ)
    (system : DenseSystemWord) (coset : CosetWord) :
    ℕ × (DenseSystemWord × CosetWord) :=
  (List.range count).foldl
    (fun state entry =>
      (densePivotFoldClientProgram p exponent).run
        (state, entry))
    (0, (system, coset))

/-- The pivot fold state after zero steps is the initial system and coset. -/
@[simp] theorem densePivotFoldState_zero
    (p exponent : ℕ)
    (system : DenseSystemWord) (coset : CosetWord) :
    densePivotFoldState p exponent 0 system coset =
      (0, (system, coset)) := rfl

/-- A successor fold appends the new physical position to the
previous framed schedule. -/
theorem densePivotFoldState_succ
    (p exponent count : ℕ)
    (system : DenseSystemWord) (coset : CosetWord) :
    densePivotFoldState p exponent (count + 1) system coset =
      (densePivotFoldClientProgram p exponent).run
        (densePivotFoldState p exponent count system coset,
          count) := by
  simp [densePivotFoldState, List.range_succ,
    List.foldl_append]

/-- At each scheduled prefix, the physical counter, canonical
matrix/coset shapes, and processed diagonal prefix agree with the
number of consumed entries. -/
theorem densePivotFoldState_invariants
    (p exponent count : ℕ)
    (system : DenseSystemWord) (coset : CosetWord)
    (hp : p.Prime) (hexponent : 0 < exponent)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hcoset : CosetValid (p ^ exponent) coset)
    (hwidth : coset.1 = system.1)
    (hcount : count ≤ min system.1 system.2.length) :
    let result := densePivotFoldState p exponent count
      system coset
    result.1 = count ∧
      DenseSystemValid (p ^ exponent) result.2.1 ∧
      CosetValid (p ^ exponent) result.2.2 ∧
      result.2.1.1 = system.1 ∧
      result.2.1.2.length = system.2.length ∧
      result.2.2.1 = result.2.1.1 ∧
      DenseProcessedBlockSeparated count result.2.1 ∧
      DenseDiagonalPrefix count result.2.1 := by
  induction count with
  | zero =>
      dsimp only [densePivotFoldState_zero]
      refine ⟨rfl, hvalid, hcoset, rfl, rfl, hwidth,
        ?_, denseDiagonalPrefix_zero system⟩
      intro row _ column _ hcross
      rcases hcross with ⟨hrow, _⟩ | ⟨_, hcolumn⟩
      · omega
      · omega
  | succ count ih =>
      have hprevious : count ≤ min system.1 system.2.length := by
        omega
      have hbefore := ih hprevious
      let previous := densePivotFoldState p exponent count
        system coset
      have hinside : count < min previous.2.1.1
          previous.2.1.2.length := by
        rw [hbefore.2.2.2.1,
          hbefore.2.2.2.2.1]
        omega
      have hstep := densePivotFoldClientProgram_invariants
        p exponent count count previous.2.1 previous.2.2
          hp hexponent hbefore.2.1 hbefore.2.2.1
          hbefore.2.2.2.2.2.1 hinside
          hbefore.2.2.2.2.2.2.1
          hbefore.2.2.2.2.2.2.2
      rw [densePivotFoldState_succ]
      dsimp only at hbefore hstep ⊢
      have hpreviousEq : previous =
          (count, (previous.2.1, previous.2.2)) := by
        exact Prod.ext hbefore.1 (Prod.ext rfl rfl)
      rw [← hpreviousEq] at hstep
      dsimp only [previous] at hstep
      refine ⟨hstep.1, hstep.2.1, hstep.2.2.1,
        hstep.2.2.2.1.trans hbefore.2.2.2.1,
        hstep.2.2.2.2.1.trans hbefore.2.2.2.2.1,
        hstep.2.2.2.2.2.1,
        hstep.2.2.2.2.2.2.1,
        hstep.2.2.2.2.2.2.2⟩

/-- The bounded rectangular fold has a complete diagonal support
profile, including zero tails when the matrix is not square. -/
theorem densePivotFoldState_diagonalProfile
    (p exponent : ℕ)
    (system : DenseSystemWord) (coset : CosetWord)
    (hp : p.Prime) (hexponent : 0 < exponent)
    (hvalid : DenseSystemValid (p ^ exponent) system)
    (hcoset : CosetValid (p ^ exponent) coset)
    (hwidth : coset.1 = system.1) :
    let output := (densePivotFoldState p exponent
      (min system.1 system.2.length) system coset).2.1
    DenseSystemValid (p ^ exponent) output ∧
      DenseDiagonalProfile output := by
  have h := densePivotFoldState_invariants p exponent
    (min system.1 system.2.length) system coset hp
      hexponent hvalid hcoset hwidth (le_refl _)
  dsimp only at h ⊢
  refine ⟨h.2.1, ?_⟩
  apply denseDiagonalProfile_of_terminalPrefix _
    (min system.1 system.2.length)
  · rw [h.2.2.2.1, h.2.2.2.2.1]
  · exact h.2.2.2.2.2.2.2
  · exact h.2.2.2.2.2.2.1

end SymPlGH.Bridge.FiniteNetworkCyclicSmith
