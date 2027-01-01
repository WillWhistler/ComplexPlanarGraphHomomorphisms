module

public import SymPlGH.Problem.TwoSorted.TwoSortedTwinLiftValue

/-!
# Official two-sorted phase twin lift

The phase lift is an exact finite two-sorted presentation. Unary field
tables are constant on phase fibres, and the graph and mark rows are
preserved. The official `fieldedValue` satisfies the two-shore
degree-filter identity.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open scoped Classical

/-- The fielded value of an input is its weighted base value with the field weights. -/
theorem fieldedValue_eq_weightedBaseValue
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (input : FieldedInput P) :
    fieldedValue P input =
      input.graph.val.weightedBaseValue
        (Classical.choose input.graph.property)
        P.block
        (fun v c => ((input.leftMarks v).map
          (fun label => P.leftFields.get label c)).prod)
        (fun v c => ((input.rightMarks v).map
          (fun label => P.rightFields.get label c)).prod) := by
  rfl

/-- The phase twin lift as an official finite two-sorted presentation.
The unary palettes ignore the phase coordinate. -/
noncomputable def phaseLiftPresentation
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (leftOrder rightOrder : ℕ)
    (leftRoot rightRoot : P.field.K) :
    Presentation (leftColours * leftOrder)
      (rightColours * rightOrder) where
  field := P.field
  block := fun a b =>
    let ai : Fin leftColours × Fin leftOrder := finProdFinEquiv.symm a
    let bj : Fin rightColours × Fin rightOrder := finProdFinEquiv.symm b
    P.block ai.1 bj.1 * leftRoot ^ ai.2.val * rightRoot ^ bj.2.val
  leftFields := P.leftFields.map (fun f c =>
    f (finProdFinEquiv.symm c).1)
  rightFields := P.rightFields.map (fun f c =>
    f (finProdFinEquiv.symm c).1)

/-- Keep the plane multigraph and each unary label occurrence while
moving to the phase-lifted fixed palette. -/
noncomputable def phaseLiftInput
    {leftColours rightColours : ℕ}
    (P : Presentation leftColours rightColours)
    (leftOrder rightOrder : ℕ)
    (leftRoot rightRoot : P.field.K)
    (input : FieldedInput P) :
    FieldedInput (phaseLiftPresentation P
      leftOrder rightOrder leftRoot rightRoot) := by
  let Q := phaseLiftPresentation P
    leftOrder rightOrder leftRoot rightRoot
  have hleftLen : P.leftFields.length = Q.leftFields.length := by
    simp [Q, phaseLiftPresentation]
  have hrightLen : P.rightFields.length = Q.rightFields.length := by
    simp [Q, phaseLiftPresentation]
  exact {
    graph := input.graph
    leftMarks := fun v =>
      (input.leftMarks v).map (Fin.cast hleftLen)
    rightMarks := fun v =>
      (input.rightMarks v).map (Fin.cast hrightLen)
  }

end SymPlGH.TwoSorted
