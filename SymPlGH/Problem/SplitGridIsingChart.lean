module

public import SymPlGH.Problem.SplitMarkedGridValue
public import SymPlGH.Problem.SplitGridGaugeValue
public import SymPlGH.Problem.SplitInsertionParityProgram
public import SymPlGH.Problem.SplitProductFP

/-!
# The Ising form of a split grid

The edge phase is a pair of endpoint gauges times independent Ising
phases. At each degree the gauged shore row is a scalar times a
sign character. This is the value calculation in
the normalized two-shore presentation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement SymPlGH.GHStatement
open scoped BigOperators

/-- Fixed gauge, scalar and character tables for a normalized grid.
The inactivity laws use the canonical support of the two factors. -/
structure GridIsingChart {layers : ℕ} {L R : Type}
    (F : ExactFieldPresentation) (D : SplitPeriodicTables layers L R F.K) where
  left : ShoreInsertionTable layers
  right : ShoreInsertionTable layers
  phase : Fin layers → F.K
  leftGauge : (Fin layers → Fin 2) → F.K
  rightGauge : (Fin layers → Fin 2) → F.K
  leftScalar : Fin left.period → F.K
  rightScalar : Fin right.period → F.K
  edgePhase : ∀ x y, D.gridPhase x y = (leftGauge x * rightGauge y) * IsingGrid.kernel phase x y
  leftRow : ∀ degree x, leftGauge x ^ degree * D.gridLeft.read degree x =
    leftScalar (left.residue degree) * isingCubeCharacter F (left.insertionAt degree) x
  rightRow : ∀ degree y, rightGauge y ^ degree * D.gridRight.read degree y =
    rightScalar (right.residue degree) * isingCubeCharacter F (right.insertionAt degree) y
  leftActive : ∀ degree, left.activeAt degree = true ↔ leftScalar (left.residue degree) ≠ 0
  rightActive : ∀ degree, right.activeAt degree = true ↔ rightScalar (right.residue degree) ≠ 0
  leftInactive : ∀ degree, left.activeAt degree = false → ∀ a, D.hadamardLeft.read degree a = 0
  rightInactive : ∀ degree, right.activeAt degree = false → ∀ b, D.hadamardRight.read degree b = 0

namespace GridIsingChart

variable {layers : ℕ} {L R : Type}
variable {F : ExactFieldPresentation} {D : SplitPeriodicTables layers L R F.K}
variable (C : GridIsingChart F D)

/-- The Ising weight of a layer: its phase times its `rho` value. -/
def weights (j : Fin layers) : F.K :=
  C.phase j * D.rho j

/-- The scalar at a vertex for a power, from the shore scalar of the residue of the powered degree. -/
def vertexScalar (input : PlaneInput) (power : ℕ)
    (v : Fin input.toOrdinaryInput.val.vertices) : F.K :=
  input.joinVertexFunction
    (fun x => C.leftScalar (C.left.residue (power * input.val.leftDegree x)))
    (fun y => C.rightScalar (C.right.residue (power * input.val.rightDegree y))) v

/-- The vertices that carry an insertion on layer `j` for a power, by the insertion bits of the
    powered degree. -/
def sites (input : PlaneInput) (power : ℕ) (j : Fin layers)
    (v : Fin input.toOrdinaryInput.val.vertices) : Bool :=
  input.joinVertexFunction
    (fun x => C.left.insertionAt (power * input.val.leftDegree x) j)
    (fun y => C.right.insertionAt (power * input.val.rightDegree y) j) v

/-- The powered grid value is a layered Ising sum. -/
theorem poweredGridValue_eq_layered (input : PlaneInput) (power : ℕ) :
    D.poweredWeightedGridValue power input.val (Classical.choose input.property) =
      layeredIsingSum F
        (input.toOrdinaryInput.val.toGraph (Classical.choose input.toOrdinaryInput.property))
        (fun j => C.weights j ^ power) (C.vertexScalar input power) (C.sites input power) := by
  let g := input.val
  let h : g.Valid := Classical.choose input.property
  have edge (x y : Fin layers → Fin 2) :
      D.gridPhase x y ^ power * IsingGrid.kernel (fun j => D.rho j ^ power) x y =
        (C.leftGauge x ^ power * C.rightGauge y ^ power) *
          IsingGrid.kernel (fun j => C.weights j ^ power) x y := by
    unfold weights
    rw [← IsingGrid.kernel_pow, ← IsingGrid.kernel_pow, C.edgePhase,
      ← mul_pow, ← mul_pow, IsingGrid.kernel_mul, mul_assoc]
    exact mul_pow _ _ _
  unfold SplitPeriodicTables.poweredWeightedGridValue SplitPeriodicTables.gridValueWithAmplitudes
  simp_rw [edge]
  rw [weightedEdgeTableValue_gauge]
  simp_rw [← pow_mul, C.leftRow, C.rightRow]
  exact IsingGrid.weightedKernelValue_eq_layered F input _
    (fun v => C.leftScalar (C.left.residue (power * g.leftDegree v)))
    (fun v => C.rightScalar (C.right.residue (power * g.rightDegree v)))
    (fun v => C.left.insertionAt (power * g.leftDegree v))
    (fun v => C.right.insertionAt (power * g.rightDegree v))

/-- The split periodic grid value is a layered Ising sum with the chart's weights, vertex scalars
    and sites. -/
theorem gridValue_eq_layered [Fintype L] [Fintype R] (input : PlaneInput) :
    SplitPeriodicTables.gridValue F D input =
      layeredIsingSum F
        (input.toOrdinaryInput.val.toGraph (Classical.choose input.toOrdinaryInput.property))
        C.weights (C.vertexScalar input 1) (C.sites input 1) := by
  simpa only [SplitPeriodicTables.gridValue, pow_one] using C.poweredGridValue_eq_layered input 1

end GridIsingChart
end SymPlGH.TwoSorted
