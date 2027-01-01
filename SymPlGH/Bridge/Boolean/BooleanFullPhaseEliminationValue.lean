module

public import SymPlGH.Bridge.Boolean.BooleanFullPhaseFoldValue
public import SymPlGH.Bridge.Boolean.BooleanFullPhaseTerminalValue
public import SymPlGH.Complexity.Structured.BooleanFullPhaseElimSymmetry
public import SymPlGH.Complexity.Structured.BooleanFullPhaseGaussianPair

/-!
# Exact value of the physical full-phase elimination program

The source-paid pivot loop ends at a zero-polar represented table.
Its remaining unary phases and its extracted block tags evaluate the
original Boolean quadratic sum exactly. The vectors need not form a
basis of the ambient space: the statement evaluates the supplied
coordinate sum, including any repeated vectors.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Core
open SymPlGH.Complexity.Structured
open LinearMap (BilinForm)
open scoped Classical BigOperators

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
variable {C : BilinForm (ZMod 2) V}
variable {K : Type*} [CommRing K]

/-- Function-framed matrix and phase rows are square and aligned. -/
theorem booleanFullPhaseOfFn_wellFormed
    {n : ℕ} (matrix : Fin n → Fin n → Bool)
    (phases : Fin n → Fin 4) :
    BooleanFullPhaseTable.WellFormed
      (booleanMatrixOfFn matrix, List.ofFn phases) := by
  constructor
  · simp [booleanMatrixOfFn]
  · intro row hrow
    simp only [booleanMatrixOfFn, List.mem_ofFn] at hrow
    obtain ⟨i, rfl⟩ := hrow
    simp [booleanMatrixOfFn]

/-- The physical elimination output evaluates a represented mod-four
quadratic coordinate sum. The remaining phase row is multiplied by
the accumulator, with no unproved terminal normal-form assumption. -/
theorem BooleanModFourQuadratic.elimination_value
    {n : ℕ} (Q : BooleanModFourQuadratic C)
    (ι : K) (hι : ι ^ 2 = -1)
    (basis : Fin n → V)
    (matrix : Fin n → Fin n → Bool)
    (phases : Fin n → Fin 4)
    (hmatrix : ∀ i j, boolToF2 (matrix i j) =
      C (basis i) (basis j))
    (hphases : ∀ i,
      ((phases i).val : ZMod 4) = Q (basis i))
    (hwell : BooleanFullPhaseTable.WellFormed
      (booleanMatrixOfFn matrix, List.ofFn phases)) :
    let output := booleanFullPhaseElimination
      (booleanMatrixOfFn matrix, List.ofFn phases)
    SymPlGH.Bridge.BooleanModFourQuadratic.coordinateValue
        Q ι basis =
      gaussianPairValue ι
          (gaussianBlockProduct output.2.1 output.2.2) *
        gaussianPairValue ι
          (gaussianBlockProduct output.1.2 []) := by
  let table : BooleanFullPhaseBranchInput :=
    (booleanMatrixOfFn matrix, List.ofFn phases)
  let output := booleanFullPhaseElimination table
  have hsymMatrix : ∀ i j, matrix i j = matrix j i := by
    intro i j
    have h := (hmatrix i j).trans
      ((Q.polar_symmetric (basis i) (basis j)).trans
        (hmatrix j i).symm)
    cases hij : matrix i j <;>
      cases hji : matrix j i <;>
        simp_all [boolToF2]
  have hsym : BooleanMatrixSymmetricTotal table.1 := by
    exact booleanMatrixOfFn_symmetricTotal matrix hsymMatrix
  obtain ⟨m, residual, nextMatrix, nextPhases,
      htable, hmatrixNext, hphasesNext, hvalue⟩ :=
    SymPlGH.Bridge.BooleanModFourQuadratic.elimination_repValue
      C Q ι hι basis matrix phases hmatrix hphases hwell
  have hfinal : output.1 =
      (booleanMatrixOfFn nextMatrix,
        List.ofFn nextPhases) := by
    simpa [output, table] using htable
  have hlength : output.1.1.length = m := by
    rw [hfinal]
    simp [booleanMatrixOfFn]
  have hzero (i j : Fin m) : nextMatrix i j = false := by
    have hphysical := booleanFullPhaseElimination_zeroPolar
      table hwell hsym i.val j.val
        (by change i.val < output.1.1.length
            rw [hlength]
            exact i.isLt)
        (by change j.val < output.1.1.length
            rw [hlength]
            exact j.isLt)
    have hphysical' :
        booleanMatrixGet (booleanMatrixOfFn nextMatrix)
          (i.val, j.val) = false := by
      change booleanMatrixGet output.1.1
        (i.val, j.val) = false at hphysical
      simpa [hfinal] using hphysical
    simpa [booleanMatrixGet_ofFn] using hphysical'
  have hpolar (i j : Fin m) :
      C (residual i) (residual j) = 0 := by
    rw [← hmatrixNext i j, hzero]
    rfl
  have hterminal :=
    SymPlGH.Bridge.BooleanModFourQuadratic.terminal_gaussian_pair_value
      Q residual nextPhases hpolar hphasesNext ι hι
  have hterminal' :
      SymPlGH.Bridge.BooleanModFourQuadratic.coordinateValue
          Q ι residual =
        gaussianPairValue ι
          (gaussianBlockProduct
            (Finset.univ.toList.map nextPhases) []) := by
    unfold SymPlGH.Bridge.BooleanModFourQuadratic.coordinateValue
    convert hterminal using 1
    apply Finset.sum_congr
    · ext bits
      simp
    · intro bits _
      rfl
  have hlistValue :
      gaussianPairValue ι
        (gaussianBlockProduct
          (Finset.univ.toList.map nextPhases) []) =
      gaussianPairValue ι
        (gaussianBlockProduct (List.ofFn nextPhases) []) := by
    rw [gaussianBlockProduct_value ι hι,
      gaussianBlockProduct_value ι hι]
    simp only [List.map_map, List.map_nil,
      List.prod_nil, mul_one, List.map_ofFn,
      List.prod_ofFn]
    rw [Finset.prod_map_toList]
  change SymPlGH.Bridge.BooleanModFourQuadratic.coordinateValue
      Q ι basis = _
  rw [show output.1.2 = List.ofFn nextPhases by
    simpa [output, table] using congrArg Prod.snd htable]
  calc
    SymPlGH.Bridge.BooleanModFourQuadratic.coordinateValue
        Q ι basis =
      gaussianPairValue ι
          (gaussianBlockProduct output.2.1 output.2.2) *
        SymPlGH.Bridge.BooleanModFourQuadratic.coordinateValue
          Q ι residual := by simpa [output, table] using hvalue
    _ = gaussianPairValue ι
          (gaussianBlockProduct output.2.1 output.2.2) *
        gaussianPairValue ι
          (gaussianBlockProduct (List.ofFn nextPhases) []) := by
      rw [hterminal', hlistValue]

/-- The checked polynomial-time signed-pair producer denotes the
entire represented coordinate sum. -/
theorem BooleanModFourQuadratic.gaussianPair_value
    {n : ℕ} (Q : BooleanModFourQuadratic C)
    (ι : K) (hι : ι ^ 2 = -1)
    (basis : Fin n → V)
    (matrix : Fin n → Fin n → Bool)
    (phases : Fin n → Fin 4)
    (hmatrix : ∀ i j, boolToF2 (matrix i j) =
      C (basis i) (basis j))
    (hphases : ∀ i,
      ((phases i).val : ZMod 4) = Q (basis i))
    (hwell : BooleanFullPhaseTable.WellFormed
      (booleanMatrixOfFn matrix, List.ofFn phases)) :
    SymPlGH.Bridge.BooleanModFourQuadratic.coordinateValue
        Q ι basis =
      gaussianPairValue ι
        (booleanFullPhaseGaussianPair
          (booleanMatrixOfFn matrix,
            List.ofFn phases)) := by
  rw [booleanFullPhaseGaussianPair,
    gaussianPairValue_mul ι hι]
  exact SymPlGH.Bridge.BooleanModFourQuadratic.elimination_value
    Q ι hι basis matrix phases hmatrix hphases hwell

/-- Canonical finite tables discharge the physical shape premise. -/
theorem BooleanModFourQuadratic.gaussianPair_value_ofFn
    {n : ℕ} (Q : BooleanModFourQuadratic C)
    (ι : K) (hι : ι ^ 2 = -1)
    (basis : Fin n → V)
    (matrix : Fin n → Fin n → Bool)
    (phases : Fin n → Fin 4)
    (hmatrix : ∀ i j, boolToF2 (matrix i j) =
      C (basis i) (basis j))
    (hphases : ∀ i,
      ((phases i).val : ZMod 4) = Q (basis i)) :
    SymPlGH.Bridge.BooleanModFourQuadratic.coordinateValue
        Q ι basis =
      gaussianPairValue ι
        (booleanFullPhaseGaussianPair
          (booleanMatrixOfFn matrix,
            List.ofFn phases)) :=
  SymPlGH.Bridge.BooleanModFourQuadratic.gaussianPair_value
    Q ι hι basis matrix phases hmatrix hphases
      (booleanFullPhaseOfFn_wellFormed matrix phases)

end SymPlGH.Bridge
