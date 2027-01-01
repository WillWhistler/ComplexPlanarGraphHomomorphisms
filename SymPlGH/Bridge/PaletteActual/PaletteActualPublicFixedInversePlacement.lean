module

public import SymPlGH.Bridge.PaletteActual.PaletteActualFixedCSPSeedTable
public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicConstraintPlacementWriterMatrix

/-!
# Public constraint placement with a fixed reciprocal crossing

The source contains the literal public constraint, unary global width,
and one actual narrow diagonal code. The inverse route is printed from
the public canonical permutation table using one fixed projective
reciprocal crossing. Thus there is no per-occurrence inverse-route
gadget in the source. Repeated-variable identification remains in the
narrow diagonal code and is handled by a separate physical compiler.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Diagram.OrderedGadget
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {F : Type} [Field F] {d : ℕ}

/-- Only the narrow actual diagonal remains source-paid. Both local
crossings and their budgets are fixed compiler parameters. -/
noncomputable def publicFixedInversePlacementWriter
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (crossing inverseCrossing :
      ActualPaletteFixedWidthOperator palette 2)
    (crossingBudget inverseBudget : ℕ) :
    Program (PublicScopeRouteInput ×
      ActualPaletteAnyWidthOperator palette)
      (ActualPaletteAnyWidthOperator palette)
      (prodBitEncoding publicScopeRouteInputBitEncoding
        (actualPaletteAnyWidthOperatorBitEncoding palette
          signatureEncoding))
      (actualPaletteAnyWidthOperatorBitEncoding palette
        signatureEncoding) := by
  let R := publicScopeRouteInputBitEncoding
  let A := actualPaletteAnyWidthOperatorBitEncoding palette
    signatureEncoding
  let Input := prodBitEncoding R A
  let route : Program _ _ Input R := projectFirst R A
  let narrow : Program _ _ Input A := projectSecond R A
  let table := publicScopeFinitePermutationTableProgram.comp route
  let count := (projectSecond RawConstraint.bitEncoding
    unaryNatBitEncoding).restrictInput
      (predicate := fun pair : RawConstraint × ℕ =>
        ∀ value ∈ pair.1.scope, value < pair.2 + 1)
  let width := successorUnary.comp (count.comp route)
  let inversePair := (actualPermutationTableInverseWriter
    palette signatureEncoding inverseCrossing inverseBudget).comp
      (table.fanout width)
  let inverse : Program _ _ Input A :=
    (projectSecond unaryNatBitEncoding A).comp inversePair
  exact (publicConstraintPlacementWriter palette signatureEncoding
    crossing.val crossing.property crossingBudget).comp
      (route.fanout (narrow.fanout inverse))

/-- The placement writer prints the constraint placement with the fixed crossing and its
    reciprocal. -/
@[simp] theorem publicFixedInversePlacementWriter_run
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (crossing inverseCrossing :
      ActualPaletteFixedWidthOperator palette 2)
    (crossingBudget inverseBudget : ℕ)
    (item : RawConstraint) (n : ℕ)
    (hbound : ∀ value ∈ item.scope, value < n + 1)
    (narrow : ActualPaletteAnyWidthOperator palette) :
    (publicFixedInversePlacementWriter palette signatureEncoding
      crossing inverseCrossing crossingBudget inverseBudget).run
        (⟨(item, n), hbound⟩, narrow) =
      (publicConstraintPlacementWriter palette signatureEncoding
        crossing.val crossing.property crossingBudget).run
        (⟨(item, n), hbound⟩,
          (narrow,
            ((actualPermutationTableInverseWriter palette
              signatureEncoding inverseCrossing inverseBudget).run
                (⟨n, (publicScopeRoutePerm item (n + 1) hbound :
                  Fin (n + 1) → Fin (n + 1))⟩,
                  n + 1)).2)) := by
  rfl

/-- The printed physical placement has the correct global diagonal,
with the exact projective scalar from the reversed route word. -/
theorem publicFixedInversePlacementWriter_matrix
    (palette : Palette F d)
    (signatureEncoding :
      (arity : ℕ) → BitEncoding (Signature F d arity))
    (weight : Domain d → Domain d → F)
    (hweight : ∀ x y, weight x y ≠ 0)
    (crossing inverseCrossing :
      ActualPaletteFixedWidthOperator palette 2)
    (hcrossing : crossing.val.operatorMatrix =
      weightedSwapMatrix weight)
    (scalar : Fˣ)
    (hinverseCrossing : inverseCrossing.val.operatorMatrix =
      weightedSwapMatrix
        (fun x y => (scalar : F) * (weight y x)⁻¹))
    (crossingBudget inverseBudget : ℕ)
    (hcrossingBudget : crossing.val.itemCount ≤ crossingBudget)
    (hinverseBudget : inverseCrossing.val.itemCount ≤ inverseBudget)
    (item : RawConstraint) (n : ℕ)
    (hbound : ∀ value ∈ item.scope, value < n + 1)
    (table : (Fin item.firstScope.length → Domain d) → F)
    (narrow : ActualPaletteFixedWidthOperator palette
      item.firstScope.length)
    (hnarrow : narrow.val.operatorMatrix = Matrix.diagonal table) :
    ∃ placed : ActualPaletteFixedWidthOperator palette (n + 1),
      (publicFixedInversePlacementWriter palette signatureEncoding
        crossing inverseCrossing crossingBudget inverseBudget).run
          (⟨(item, n), hbound⟩, narrow.asAnyWidth) =
        placed.asAnyWidth ∧
      placed.val.operatorMatrix =
        (((scalar ^
          (adjacentWordOfTable n
            (publicScopeRoutePerm item (n + 1) hbound)).length : Fˣ)
          : F) • Matrix.diagonal
            (fun assignment : Fin (n + 1) → Domain d =>
              table (assignment ∘
                publicFirstVariable item (n + 1) hbound))) := by
  let permutation := publicScopeRoutePerm item (n + 1) hbound
  obtain ⟨inverse, hinverseRun, hinverseMatrix⟩ :=
    actualPermutationTableInverseWriter_matrix palette
      signatureEncoding n inverseBudget permutation weight hweight
      scalar inverseCrossing hinverseCrossing hinverseBudget
  obtain ⟨placed, hrun, hvalue⟩ :=
    publicConstraintPlacementWriter_matrix palette signatureEncoding
      weight hweight crossing.val crossing.property hcrossing
      crossingBudget hcrossingBudget item n hbound table narrow
      hnarrow inverse
      (scalar ^ (adjacentWordOfTable n permutation).length)
      hinverseMatrix
  refine ⟨placed, ?_, hvalue⟩
  rw [publicFixedInversePlacementWriter_run, hinverseRun]
  exact hrun

end SymPlGH.Bridge
