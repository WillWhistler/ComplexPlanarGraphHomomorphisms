module

public import SymPlGH.Bridge.Rational.RationalTwoPassInverseBothSweepsFinite
public import SymPlGH.Bridge.Rational.RationalMatrixVectorFinite

/-!
# Costed rational square-system recovery for XZZ interpolation

The XZZ interpolation matrix has rational entries because its rows
are counts of finite graph gadgets. The repository already supplies
a source-paid rational inverse machine and matrix-vector printer.
Their composition is the exact linear solver needed in the
paper's Lemma 6, once the graph side supplies rows and oracle answers
of polynomial encoded length.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open Matrix
open scoped Classical

abbrev Q_xZZRationalSquareSolveProgram := ratBitEncoding
abbrev QL_xZZRationalSquareSolveProgram := listBitEncoding Q_xZZRationalSquareSolveProgram
abbrev QLL_xZZRationalSquareSolveProgram := listBitEncoding QL_xZZRationalSquareSolveProgram
abbrev Input_xZZRationalSquareSolveProgram := prodBitEncoding QLL_xZZRationalSquareSolveProgram QL_xZZRationalSquareSolveProgram

/-- Invert a physically supplied rational square matrix and multiply
the inverse by the physically supplied right-hand side. The program
is total even on malformed or singular inputs. -/
noncomputable def xzzRationalSquareSolveProgram :
    Program (List (List ℚ) × List ℚ) (List ℚ) Input_xZZRationalSquareSolveProgram QL_xZZRationalSquareSolveProgram := by
  let rows := projectFirst QLL_xZZRationalSquareSolveProgram QL_xZZRationalSquareSolveProgram
  let rhs := projectSecond QLL_xZZRationalSquareSolveProgram QL_xZZRationalSquareSolveProgram
  let inverse :=
    (rationalTwoPassInverseProgram
      rationalHistoryColumnCapConstant
      rationalHistoryColumnCapExponent).comp rows
  exact rationalMatrixVectorProgram.comp (inverse.fanout rhs)

/-- The square solve program multiplies the inverse matrix with the right-hand side. -/
@[simp] theorem xzzRationalSquareSolveProgram_run
    (rows : List (List ℚ)) (rhs : List ℚ) :
    xzzRationalSquareSolveProgram.run (rows, rhs) =
      rationalMatrixVectorProgram.run
        ((rationalTwoPassInverseProgram
          rationalHistoryColumnCapConstant
          rationalHistoryColumnCapExponent).run rows,
          rhs) := by
  simp [xzzRationalSquareSolveProgram]

/-- The solver computes the inverse-matrix product on every
nonsingular finite rational square system. -/
theorem xzzRationalSquareSolveProgram_finite
    {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ)
    (b : Fin n → ℚ) (hdet : M.det ≠ 0) :
    xzzRationalSquareSolveProgram.run
      (List.ofFn (fun row : Fin n => List.ofFn (M row)),
        List.ofFn b) =
      List.ofFn (M⁻¹ *ᵥ b) := by
  rw [xzzRationalSquareSolveProgram_run,
    rationalTwoPassInverseProgram_inverse_finite M hdet]
  exact rationalMatrixVectorProgram_finite M⁻¹ b

/-- On the graph's exact interpolation equations, the same costed
program returns the unique coefficient vector. -/
theorem xzzRationalSquareSolveProgram_correct
    {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ)
    (x : Fin n → ℚ) (hdet : M.det ≠ 0) :
    xzzRationalSquareSolveProgram.run
      (List.ofFn (fun row : Fin n => List.ofFn (M row)),
        List.ofFn (M *ᵥ x)) =
      List.ofFn x := by
  rw [xzzRationalSquareSolveProgram_finite M _ hdet]
  rw [Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec]

end SymPlGH.Bridge
