module

public import SymPlGH.Problem.Ising.IsingTwoWeightPolynomial

/-!
# Nested exact interpolation for two Ising edge classes

The `m + 1` geometric nodes in each coordinate give an `(m + 1)^2`
sample grid. Nested Lagrange recovery evaluates the two-weight Ising
sum at any pair of fixed algebraic weights, including opposite signs.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement

local instance (K : Type) : DecidableEq K := Classical.decEq K

/-- Interpolating the two-weight Ising values at the parallel nodes in the first weight, and
    evaluating at `first`, recovers the value at `(first, second)`. -/
theorem twoWeightIsing_firstInterpolation
    (field : ExactFieldPresentation)
    (first second : field.K)
    (input : PlaneGraphInput)
    (selected : Fin input.val.edges.length → Bool) :
    PlanarHom.MaterializedPolynomialInterpolationMachines.recover first
      (List.ofFn fun index : Fin (input.val.edges.length + 1) =>
        (isingParallelNode field index.val,
          twoWeightIsingValue field
            (isingParallelNode field index.val) second input selected)) =
      twoWeightIsingValue field first second input selected := by
  have hnodes : Function.Injective
      (fun index : Fin (input.val.edges.length + 1) =>
        isingParallelNode field index.val) :=
    (isingParallelNode_injective field).comp Fin.val_injective
  have hvalues (index : Fin (input.val.edges.length + 1)) :
      twoWeightIsingValue field
          (isingParallelNode field index.val) second input selected =
        (twoWeightFirstPolynomial field second input selected).eval
          (isingParallelNode field index.val) :=
    (twoWeightFirstPolynomial_eval field _ second input selected).symm
  have h :=
    PlanarHom.MaterializedPolynomialInterpolationMachines.recover_ofFn_eq_eval
      first
      (fun index : Fin (input.val.edges.length + 1) =>
        isingParallelNode field index.val)
      (fun index : Fin (input.val.edges.length + 1) =>
        twoWeightIsingValue field
          (isingParallelNode field index.val) second input selected)
      hnodes (twoWeightFirstPolynomial field second input selected)
      (twoWeightFirstPolynomial_degree_lt field second input selected) hvalues
  exact h.trans (twoWeightFirstPolynomial_eval field first second input selected)

/-- Interpolating the two-weight Ising values at the parallel nodes in the second weight, and
    evaluating at `second`, recovers the value at `(first, second)`. -/
theorem twoWeightIsing_secondInterpolation
    (field : ExactFieldPresentation)
    (first second : field.K)
    (input : PlaneGraphInput)
    (selected : Fin input.val.edges.length → Bool) :
    PlanarHom.MaterializedPolynomialInterpolationMachines.recover second
      (List.ofFn fun index : Fin (input.val.edges.length + 1) =>
        (isingParallelNode field index.val,
          twoWeightIsingValue field first
            (isingParallelNode field index.val) input selected)) =
      twoWeightIsingValue field first second input selected := by
  have hnodes : Function.Injective
      (fun index : Fin (input.val.edges.length + 1) =>
        isingParallelNode field index.val) :=
    (isingParallelNode_injective field).comp Fin.val_injective
  have hvalues (index : Fin (input.val.edges.length + 1)) :
      twoWeightIsingValue field first
          (isingParallelNode field index.val) input selected =
        (twoWeightSecondPolynomial field first input selected).eval
          (isingParallelNode field index.val) :=
    (twoWeightSecondPolynomial_eval field first _ input selected).symm
  have h :=
    PlanarHom.MaterializedPolynomialInterpolationMachines.recover_ofFn_eq_eval
      second
      (fun index : Fin (input.val.edges.length + 1) =>
        isingParallelNode field index.val)
      (fun index : Fin (input.val.edges.length + 1) =>
        twoWeightIsingValue field first
          (isingParallelNode field index.val) input selected)
      hnodes (twoWeightSecondPolynomial field first input selected)
      (twoWeightSecondPolynomial_degree_lt field first input selected) hvalues
  exact h.trans (twoWeightSecondPolynomial_eval field first second input selected)

end SymPlGH.GHStatement
