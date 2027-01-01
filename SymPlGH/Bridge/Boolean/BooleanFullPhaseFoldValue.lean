module

public import SymPlGH.Bridge.Boolean.BooleanFullPhaseStepRepresentedValue

/-!
# Exact Gaussian value through the physical elimination fold

A state carries a representation of its current matrix and phase
tags by one abstract mod-four quadratic phase. The accumulator times
the Boolean coordinate sum remains equal to the initial sum through
every physical pivot. The invariant is existential so it can follow
the vector family constructed by the pivot theorem.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold
open LinearMap (BilinForm)
open scoped Classical BigOperators

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
variable (C : BilinForm (ZMod 2) V)
variable (Q : BooleanModFourQuadratic C)
variable {K : Type*} [CommRing K]

/-- A physical state represents a fixed source Gaussian sum. Its
matrix and phase tags have a common represented vector family. -/
def BooleanModFourQuadratic.ElimRepValue
    (ι source : K) (state : BooleanFullPhaseElimState) : Prop :=
  ∃ (n : ℕ) (basis : Fin n → V)
      (matrix : Fin n → Fin n → Bool)
      (phases : Fin n → Fin 4),
    state.1 = (booleanMatrixOfFn matrix, List.ofFn phases) ∧
    (∀ i j, boolToF2 (matrix i j) =
      C (basis i) (basis j)) ∧
    (∀ i, ((phases i).val : ZMod 4) = Q (basis i)) ∧
    source = gaussianPairValue ι
        (gaussianBlockProduct state.2.1 state.2.2) *
      SymPlGH.Bridge.BooleanModFourQuadratic.coordinateValue
        Q ι basis

/-- The costed one-step transition preserves the exact source sum,
including both pivot branches and a pivot-free fixed point. -/
theorem BooleanModFourQuadratic.elimStep_preserves_repValue
    (ι : K) (hι : ι ^ 2 = -1)
    (source : K) (state : BooleanFullPhaseElimState)
    (hrep : SymPlGH.Bridge.BooleanModFourQuadratic.ElimRepValue C Q ι source state) :
    SymPlGH.Bridge.BooleanModFourQuadratic.ElimRepValue C Q ι source
      (booleanFullPhaseElimStep state) := by
  rcases state with ⟨table, accum⟩
  rcases hrep with
    ⟨n, basis, matrix, phases, htable, hmatrix,
      hphases, hvalue⟩
  change table = _ at htable
  change source = gaussianPairValue ι
      (gaussianBlockProduct accum.1 accum.2) *
        SymPlGH.Bridge.BooleanModFourQuadratic.coordinateValue
          Q ι basis at hvalue
  subst table
  by_cases hfound : booleanFullPhaseBranchPivotBit
      (booleanMatrixOfFn matrix, List.ofFn phases) = true
  · obtain ⟨m, residual, nextMatrix, nextPhases,
        _, hnext, hmatrixNext, hphasesNext,
        hvalueStep⟩ :=
      booleanFullPhaseElimStep_represents_value
        C Q ι hι basis matrix phases accum
          hmatrix hphases hfound
    refine ⟨m, residual, nextMatrix, nextPhases,
      hnext, hmatrixNext, hphasesNext, ?_⟩
    exact hvalue.trans hvalueStep
  · have hno : booleanFullPhaseBranchPivotBit
        (booleanMatrixOfFn matrix,
          List.ofFn phases) = false := by
      cases h : booleanFullPhaseBranchPivotBit
        (booleanMatrixOfFn matrix,
          List.ofFn phases) <;> simp_all
    simpa [booleanFullPhaseElimStep, hno,
      BooleanModFourQuadratic.ElimRepValue] using
        (show SymPlGH.Bridge.BooleanModFourQuadratic.ElimRepValue C Q ι source
          ((booleanMatrixOfFn matrix,
            List.ofFn phases), accum) from
          ⟨n, basis, matrix, phases, rfl,
            hmatrix, hphases, hvalue⟩)

/-- Every prefix of the source-paid physical iteration keeps the
represented exact Gaussian sum. -/
theorem BooleanModFourQuadratic.elimPrefix_preserves_repValue
    (ι : K) (hι : ι ^ 2 = -1)
    (source : K) (state : BooleanFullPhaseElimState)
    (hrep : SymPlGH.Bridge.BooleanModFourQuadratic.ElimRepValue C Q ι source state)
    (markers : List ℕ) :
    SymPlGH.Bridge.BooleanModFourQuadratic.ElimRepValue C Q ι source
      (stateAfter booleanFullPhaseElimClient.run
        state markers) := by
  induction markers generalizing state with
  | nil => simpa using hrep
  | cons marker markers ih =>
      change SymPlGH.Bridge.BooleanModFourQuadratic.ElimRepValue C Q ι source
        (stateAfter booleanFullPhaseElimClient.run
          (booleanFullPhaseElimClient.run
            (state, marker)) markers)
      rw [booleanFullPhaseElimClient_run]
      exact ih (booleanFullPhaseElimStep state)
        (SymPlGH.Bridge.BooleanModFourQuadratic.elimStep_preserves_repValue C Q ι hι source
          state hrep)

/-- A canonical represented input initializes the exact invariant
with an empty Gaussian block accumulator. -/
theorem BooleanModFourQuadratic.elimInitial_repValue
    {n : ℕ} (ι : K) (hι : ι ^ 2 = -1)
    (basis : Fin n → V)
    (matrix : Fin n → Fin n → Bool)
    (phases : Fin n → Fin 4)
    (hmatrix : ∀ i j, boolToF2 (matrix i j) =
      C (basis i) (basis j))
    (hphases : ∀ i,
      ((phases i).val : ZMod 4) = Q (basis i)) :
    SymPlGH.Bridge.BooleanModFourQuadratic.ElimRepValue C Q ι
      (SymPlGH.Bridge.BooleanModFourQuadratic.coordinateValue
        Q ι basis)
      (booleanFullPhaseElimInitial
        (booleanMatrixOfFn matrix,
          List.ofFn phases)) := by
  refine ⟨n, basis, matrix, phases, rfl,
    hmatrix, hphases, ?_⟩
  rw [gaussianBlockProduct_value ι hι]
  simp [booleanFullPhaseElimInitial]

/-- The actual source-paid program reaches a represented terminal
state with precisely the initial coordinate sum. -/
theorem BooleanModFourQuadratic.elimination_repValue
    {n : ℕ} (ι : K) (hι : ι ^ 2 = -1)
    (basis : Fin n → V)
    (matrix : Fin n → Fin n → Bool)
    (phases : Fin n → Fin 4)
    (hmatrix : ∀ i j, boolToF2 (matrix i j) =
      C (basis i) (basis j))
    (hphases : ∀ i,
      ((phases i).val : ZMod 4) = Q (basis i))
    (hwell : BooleanFullPhaseTable.WellFormed
      (booleanMatrixOfFn matrix, List.ofFn phases)) :
    SymPlGH.Bridge.BooleanModFourQuadratic.ElimRepValue C Q ι
      (SymPlGH.Bridge.BooleanModFourQuadratic.coordinateValue
        Q ι basis)
      (booleanFullPhaseElimination
        (booleanMatrixOfFn matrix,
          List.ofFn phases)) := by
  rw [booleanFullPhaseElimination_eq_fold _ hwell,
    foldWords_eq_stateAfter]
  exact SymPlGH.Bridge.BooleanModFourQuadratic.elimPrefix_preserves_repValue C Q ι hι _ _
    (SymPlGH.Bridge.BooleanModFourQuadratic.elimInitial_repValue C Q ι hι basis matrix
      phases hmatrix hphases) _

end SymPlGH.Bridge
