module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicConstraintPlacementWriter
public import SymPlGH.Bridge.PaletteActual.PaletteActualPermutationTableConstraintPlacementMatrix

/-!
# Matrix law for the public-scope physical placement writer

The costed writer constructs the route permutation and padding from
the public scope. Its only per-occurrence physical resources here are
a narrow actual diagonal and an actual inverse route, with their exact
matrix equations. The crossing is a fixed compiler parameter.
-/

@[expose] public section

namespace SymPlGH.Bridge


open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Problem.CSP

variable {F : Type} [Field F] {d : ℕ}

/-- The new canonical route table removes the earlier supplied
permutation and incidence equation from the placed-diagonal theorem. -/
theorem publicConstraintPlacementWriter_matrix
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (weight : Domain d → Domain d → F)
    (hweight : ∀ x y, weight x y ≠ 0)
    (crossing : OrderedGadget F d (2 + 2))
    (hactual : crossing ∈
      (paletteRectangularGadgetClass palette).allowed 2 2)
    (hmatrix : crossing.rectangularOperatorMatrix =
      weightedSwapMatrix weight)
    (localBudget : ℕ)
    (hlocal : crossing.itemCount ≤ localBudget)
    (item : RawConstraint) (n : ℕ)
    (hbound : ∀ value ∈ item.scope, value < n + 1)
    (table : (Fin item.firstScope.length → Domain d) → F)
    (narrow : ActualPaletteFixedWidthOperator palette
      item.firstScope.length)
    (hnarrow : narrow.val.operatorMatrix = Matrix.diagonal table)
    (inverse : ActualPaletteFixedWidthOperator palette (n + 1))
    (scalar : Fˣ)
    (hinverse : inverse.val.operatorMatrix *
      adjacentWordMatrix weight
        ((adjacentWordOfTable n
          (publicScopeRoutePerm item (n + 1) hbound)).map
            (adjacentSlotOfFin n)) =
      (scalar : F) •
        (1 : Matrix (Fin (n + 1) → Domain d)
          (Fin (n + 1) → Domain d) F)) :
    ∃ placed : ActualPaletteFixedWidthOperator palette (n + 1),
      (publicConstraintPlacementWriter palette signatureEncoding
        crossing hactual localBudget).run
          (⟨(item, n), hbound⟩,
            (narrow.asAnyWidth, inverse.asAnyWidth)) =
        placed.asAnyWidth ∧
      placed.val.operatorMatrix =
        (scalar : F) • Matrix.diagonal
          (fun assignment : Fin (n + 1) → Domain d =>
            table (assignment ∘
              publicFirstVariable item (n + 1) hbound)) := by
  have hrow := publicScopeRouteRow_length item (n + 1) hbound
  have hle : item.firstScope.length ≤ n + 1 := by
    unfold publicScopeRouteRow at hrow
    simp only [List.length_append] at hrow
    omega
  have hwidth : item.firstScope.length +
      ((n + 1) - item.firstScope.length) = n + 1 := by omega
  let permutation := publicScopeRoutePerm item (n + 1) hbound
  obtain ⟨placed, hrun, hplaced⟩ :=
    actualPermutationTableConstraintPlacementProgram_matrix
      palette signatureEncoding n item.firstScope.length
      ((n + 1) - item.firstScope.length) localBudget hwidth
      permutation weight hweight crossing hactual hmatrix hlocal
      table narrow hnarrow inverse scalar hinverse
  refine ⟨placed, ?_, ?_⟩
  · rw [publicConstraintPlacementWriter_run]
    exact hrun
  · have htable :
        (fun assignment : Fin (n + 1) → Domain d =>
          table ((assignment ∘ permutation) ∘
            Fin.cast hwidth ∘
            Fin.castAdd ((n + 1) - item.firstScope.length))) =
        (fun assignment : Fin (n + 1) → Domain d =>
          table (assignment ∘
            publicFirstVariable item (n + 1) hbound)) := by
      funext assignment
      congr 1
      funext position
      change assignment
          (permutation
            (Fin.cast hwidth
              (Fin.castAdd ((n + 1) - item.firstScope.length)
                position))) =
        assignment (publicFirstVariable item (n + 1) hbound position)
      exact congrArg assignment
        (publicScopeRoutePerm_first item (n + 1)
          ((n + 1) - item.firstScope.length) hbound hwidth position)
    rw [htable] at hplaced
    exact hplaced

end SymPlGH.Bridge
