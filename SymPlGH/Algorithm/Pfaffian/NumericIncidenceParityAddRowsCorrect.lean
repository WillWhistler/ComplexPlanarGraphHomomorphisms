module

public import SymPlGH.Algorithm.Pfaffian.NumericIncidenceParityBackSubstituteMachine
public import SymPlGH.Algorithm.Pfaffian.NumericIncidenceParitySemantics

/-!
# Agreement of the standard-machine fold with triangular elimination

The physical scan agrees with semantic insertion whenever the row widths
match a well-shaped pivot table. Every numeric incidence row has that
width, and successful insertion preserves the table shape.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

private theorem boolAddRowsOptionFold_none
    (rows : List BoolParityRow) :
    rows.foldl
      (fun state row => boolAddRowsOptionStep (state, row)) none =
        none := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
      simpa [boolAddRowsOptionStep] using ih

/-- On exact-width input, the standard-machine outer fold computes the
same optional basis as recursive semantic row insertion. -/
theorem boolAddRowsOptionFold_eq_basisAddRows
    (basis : BoolParityBasis) (rows : List BoolParityRow)
    (hshape : boolBasisWellShaped basis)
    (hwidth : ∀ row ∈ rows, row.1.length = basis.length) :
    rows.foldl
      (fun state row => boolAddRowsOptionStep (state, row))
      (some basis) = boolBasisAddRows basis rows := by
  induction rows generalizing basis with
  | nil => rfl
  | cons row rest ih =>
      have hrow : row.1.length = basis.length :=
        hwidth row (by simp)
      have hrest : ∀ nextRow ∈ rest,
          nextRow.1.length = basis.length := by
        intro nextRow hmem
        exact hwidth nextRow (by simp [hmem])
      rw [List.foldl_cons]
      simp only [boolAddRowsOptionStep, Option.bind_some]
      rw [boolInsertScan_eq_basisInsert basis row hshape hrow]
      cases hinsert : boolBasisInsert basis row with
      | none =>
          change rest.foldl
            (fun state row => boolAddRowsOptionStep (state, row)) none =
              boolBasisAddRows basis (row :: rest)
          simp [boolBasisAddRows, hinsert,
            boolAddRowsOptionFold_none]
      | some next =>
          obtain ⟨hlength, hnextShape⟩ :=
            boolBasisInsert_some_shape basis next row
              hshape hrow hinsert
          have hnextWidth : ∀ nextRow ∈ rest,
              nextRow.1.length = next.length := by
            intro nextRow hmem
            rw [hlength]
            exact hrest nextRow hmem
          change rest.foldl
            (fun state row => boolAddRowsOptionStep (state, row))
              (some next) = boolBasisAddRows basis (row :: rest)
          rw [ih next hnextShape hnextWidth]
          simp [boolBasisAddRows, hinsert]

end SymPlGH.Algorithm.Pfaffian
