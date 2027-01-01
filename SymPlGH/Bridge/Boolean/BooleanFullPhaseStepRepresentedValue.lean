module

public import SymPlGH.Bridge.Boolean.BooleanFullPhaseElimStepValue
public import SymPlGH.Complexity.Structured.BooleanFullPhaseShrinkRepresentation
public import SymPlGH.Complexity.Structured.BooleanFullPhaseElimInvariant
public import SymPlGH.Complexity.Structured.BooleanFullPhaseElimination

/-!
# Representation and exact value after one full-phase step

A successful physical pivot produces a smaller represented matrix and
phase row. The extracted Gaussian block times the new coordinate sum
equals the prior accumulated block times the old coordinate sum.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open LinearMap (BilinForm)
open scoped Classical BigOperators

/-- A selected physical branch preserves both the represented phase
and its exact accumulated Gaussian value. -/
theorem booleanFullPhaseElimStep_represents_value
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {K : Type*} [CommRing K]
    {n : ℕ}
    (C : BilinForm (ZMod 2) V)
    (Q : BooleanModFourQuadratic C)
    (ι : K) (hι : ι ^ 2 = -1)
    (basis : Fin n → V)
    (matrix : Fin n → Fin n → Bool)
    (phases : Fin n → Fin 4)
    (accum : List (Fin 4) × List (Fin 4 × Fin 4))
    (hMatrix : ∀ i j,
      boolToF2 (matrix i j) = C (basis i) (basis j))
    (hPhases : ∀ i,
      ((phases i).val : ZMod 4) = Q (basis i))
    (hfound : booleanFullPhaseBranchPivotBit
      (booleanMatrixOfFn matrix, List.ofFn phases) = true) :
    ∃ (m : ℕ) (residual : Fin m → V)
        (nextMatrix : Fin m → Fin m → Bool)
        (nextPhases : Fin m → Fin 4),
      m < n ∧
        (booleanFullPhaseElimStep
          ((booleanMatrixOfFn matrix, List.ofFn phases), accum)).1 =
            (booleanMatrixOfFn nextMatrix,
              List.ofFn nextPhases) ∧
        (∀ i j,
          boolToF2 (nextMatrix i j) =
            C (residual i) (residual j)) ∧
        (∀ i,
          ((nextPhases i).val : ZMod 4) = Q (residual i)) ∧
        gaussianPairValue ι
            (gaussianBlockProduct accum.1 accum.2) *
          SymPlGH.Bridge.BooleanModFourQuadratic.coordinateValue
            Q ι basis =
        gaussianPairValue ι
            (gaussianBlockProduct
              (booleanFullPhaseElimStep
                ((booleanMatrixOfFn matrix,
                  List.ofFn phases), accum)).2.1
              (booleanFullPhaseElimStep
                ((booleanMatrixOfFn matrix,
                  List.ofFn phases), accum)).2.2) *
          SymPlGH.Bridge.BooleanModFourQuadratic.coordinateValue
            Q ι residual := by
  let table : BooleanFullPhaseBranchInput :=
    (booleanMatrixOfFn matrix, List.ofFn phases)
  obtain ⟨position, hposition⟩ :=
    (booleanFullPhaseBranchPivotBit_iff table).mp
      (by simpa [table] using hfound)
  by_cases hdiag : booleanFullPhaseDiagonalFound table = true
  · have hselected :
        (booleanFullDiagonalShrink table).1 =
          some position := by
      simpa [booleanFullPhaseBranchShrink, hdiag]
        using hposition
    obtain ⟨p, hp, hpos, hbit⟩ :=
      booleanFullDiagonalShrink_selected_sound
        table position hselected
    let pivot : Fin n :=
      ⟨p, by simpa [table, booleanMatrixOfFn] using hp⟩
    have hselected' :
        (booleanFullDiagonalShrink
          (booleanMatrixOfFn matrix, List.ofFn phases)).1 =
            some (pivot.val, pivot.val) := by
      simpa [table, pivot, hpos] using hselected
    have hpivot : C (basis pivot) (basis pivot) = 1 := by
      have hbit' : matrix pivot pivot = true := by
        have hphysical : booleanMatrixGet
            (booleanMatrixOfFn matrix)
              (pivot.val, pivot.val) = true := by
          simpa [table, pivot] using hbit
        exact (booleanMatrixGet_ofFn
          matrix pivot pivot).symm.trans hphysical
      simpa [hbit'] using (hMatrix pivot pivot).symm
    let old : Fin (n - 1) → Fin n := fun i =>
      ((SymPlGH.Encoding.FinRemoval.removeOneEquivOfIndex
        pivot).symm i).val
    let residual : Fin (n - 1) → V := fun i =>
      diagonalPivotRemainder C (basis pivot) (basis (old i))
    let nextMatrix : Fin (n - 1) → Fin (n - 1) → Bool :=
      fun i j => booleanFullDiagonalCell
        ((pivot.val, booleanMatrixOfFn matrix), List.ofFn phases)
          ((old i).val, (old j).val)
    let nextPhases : Fin (n - 1) → Fin 4 :=
      fun i => booleanFullDiagonalUnary
        ((pivot.val, booleanMatrixOfFn matrix), List.ofFn phases)
          (old i).val
    have hrep := booleanFullDiagonalShrink_represents
      C Q basis matrix phases hMatrix hPhases pivot
        hselected' hpivot
    refine ⟨n - 1, residual, nextMatrix, nextPhases,
      by have := pivot.isLt; omega, ?_, ?_, ?_, ?_⟩
    · simpa [booleanFullPhaseElimStep, hfound,
        table, booleanFullPhaseBranchShrink,
        hdiag, old, residual, nextMatrix,
        nextPhases] using hrep.1
    · simpa [old, residual, nextMatrix,
        nextPhases] using hrep.2.1
    · simpa [old, residual, nextMatrix,
        nextPhases] using hrep.2.2
    · simpa [old, residual] using
        SymPlGH.Bridge.BooleanModFourQuadratic.diagonal_elim_step_value
          Q ι hι basis matrix
          phases hPhases accum pivot hselected' hpivot
  · have hdiag' : booleanFullPhaseDiagonalFound
        table = false := by
      cases h : booleanFullPhaseDiagonalFound table <;>
        simp_all
    have hselected :
        (booleanFullPhasePairShrink table).1 =
          some position := by
      simpa [booleanFullPhaseBranchShrink, hdiag']
        using hposition
    obtain ⟨hp, hr, hpr, hbit⟩ :=
      booleanFullPhasePairShrink_selected_sound
        table position hselected
    let first : Fin n :=
      ⟨position.1,
        by simpa [table, booleanMatrixOfFn] using hp⟩
    let second : Fin n :=
      ⟨position.2,
        by simpa [table, booleanMatrixOfFn] using hr⟩
    have hdistinct : first ≠ second := by
      intro heq
      have heqval := congrArg Fin.val heq
      have : first.val < second.val := hpr
      omega
    have hselected' :
        (booleanFullPhasePairShrink
          (booleanMatrixOfFn matrix, List.ofFn phases)).1 =
            some (first.val, second.val) := by
      simpa [table, first, second] using hselected
    have hpivot : C (basis first) (basis second) = 1 := by
      have hbit' : matrix first second = true := by
        have hphysical : booleanMatrixGet
            (booleanMatrixOfFn matrix)
              (first.val, second.val) = true := by
          simpa [table, first, second] using hbit
        exact (booleanMatrixGet_ofFn
          matrix first second).symm.trans hphysical
      simpa [hbit'] using (hMatrix first second).symm
    have hnone : (booleanFullDiagonalShrink table).1 =
        none := by
      cases h : (booleanFullDiagonalShrink table).1 with
      | none => rfl
      | some pivot =>
          have hyes :=
            (booleanFullPhaseDiagonalFound_iff table).mpr
              ⟨pivot, h⟩
          simp [hdiag'] at hyes
    have hsearch :
        booleanCompleteDiagonalSearchProgram.run table.1 =
          none := by
      simpa [booleanFullDiagonalShrink,
        booleanFullDiagonalStep] using hnone
    have hzero (i : Fin n) :
        C (basis i) (basis i) = 0 := by
      have hbit' :=
        (booleanCompleteDiagonalSearch_none_iff
          table.1).mp hsearch i.val
            (by simp [table, booleanMatrixOfFn])
      have hrep := hMatrix i i
      have hbit'' : matrix i i = false := by
        have hphysical : booleanMatrixGet
            (booleanMatrixOfFn matrix)
              (i.val, i.val) = false := by
          simpa [table] using hbit'
        exact (booleanMatrixGet_ofFn
          matrix i i).symm.trans hphysical
      simpa [hbit''] using hrep.symm
    let old : Fin (n - 2) → Fin n := fun i =>
      ((SymPlGH.Encoding.FinRemoval.removeTwoEquivOfDistinct
        first second hdistinct).symm i).val
    let residual : Fin (n - 2) → V := fun i =>
      alternatingPairRemainder C
        (basis first) (basis second) (basis (old i))
    let nextMatrix : Fin (n - 2) → Fin (n - 2) → Bool :=
      fun i j => booleanFullPivotPair
        (((first.val, second.val), booleanMatrixOfFn matrix),
          List.ofFn phases)
          ((old i).val, (old j).val)
    let nextPhases : Fin (n - 2) → Fin 4 :=
      fun i => booleanFullPivotUnary
        (((first.val, second.val), booleanMatrixOfFn matrix),
          List.ofFn phases)
          (old i).val
    have hrep := booleanFullPhasePairShrink_represents
      C Q basis matrix phases hMatrix hPhases
        first second (hzero first) (hzero second)
          hdistinct hselected' hpivot
    refine ⟨n - 2, residual, nextMatrix, nextPhases,
      by have := second.isLt; omega, ?_, ?_, ?_, ?_⟩
    · simpa [booleanFullPhaseElimStep, hfound,
        table, booleanFullPhaseBranchShrink,
        hdiag', old, residual, nextMatrix,
        nextPhases] using hrep.1
    · simpa [old, residual, nextMatrix,
        nextPhases] using hrep.2.1
    · simpa [old, residual, nextMatrix,
        nextPhases] using hrep.2.2
    · simpa [old, residual] using
        SymPlGH.Bridge.BooleanModFourQuadratic.pair_elim_step_value
          Q ι hι basis matrix
          phases hPhases accum first second hdistinct
            hdiag' hselected' (hzero first)
              (hzero second) hpivot

end SymPlGH.Bridge
