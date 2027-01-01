module

public import SymPlGH.Algorithm.Pfaffian.NumericIncidenceParityBasisCorrect

/-!
# Solving a finite Boolean parity system

The triangular basis is initialized with one empty pivot slot per edge.
Each vertex equation is inserted once. On success, back-substitution
chooses zero for every free edge bit and returns a concrete solution.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

/-- Add a finite row list to an existing triangular basis. -/
def boolBasisAddRows : BoolParityBasis → List BoolParityRow →
    Option BoolParityBasis
  | basis, [] => some basis
  | basis, row :: rows =>
      (boolBasisInsert basis row).bind fun next =>
        boolBasisAddRows next rows

/-- Solve an exact-width Boolean system by triangular elimination. -/
def boolSolveRows (width : ℕ) (rows : List BoolParityRow) :
    Option (List Bool) :=
  (boolBasisAddRows (List.replicate width none) rows).map
    boolBasisBackSubstitute

private theorem initialBasis_wellShaped (width : ℕ) :
    boolBasisWellShaped (List.replicate width none) := by
  induction width with
  | zero => trivial
  | succ width ih =>
      change boolBasisWellShaped (none :: List.replicate width none)
      exact ih

private theorem initialBasis_satisfied_iff (width : ℕ)
    (values : List Bool) (hvalues : values.length = width) :
    boolBasisSatisfied (List.replicate width none) values := by
  induction width generalizing values with
  | zero =>
      cases values with
      | nil => trivial
      | cons head tail => simp at hvalues
  | succ width ih =>
      cases values with
      | nil => simp at hvalues
      | cons head tail =>
          have htail : tail.length = width := by simpa using hvalues
          exact ih tail htail

/-- Elimination preserves the exact conjunction of all inserted rows.
The unsatisfiable branch has no satisfying assignment at all. -/
theorem boolBasisAddRows_spec
    (basis : BoolParityBasis) (rows : List BoolParityRow)
    (hshape : boolBasisWellShaped basis)
    (hwidth : ∀ row ∈ rows, row.1.length = basis.length) :
    match boolBasisAddRows basis rows with
    | some final =>
        final.length = basis.length ∧
        boolBasisWellShaped final ∧
        ∀ values : List Bool, values.length = basis.length →
          (boolBasisSatisfied final values ↔
            boolBasisSatisfied basis values ∧
              ∀ row ∈ rows, BoolParityRow.Satisfied row values)
    | none =>
        ∀ values : List Bool, values.length = basis.length →
          ¬(boolBasisSatisfied basis values ∧
              ∀ row ∈ rows, BoolParityRow.Satisfied row values) := by
  induction rows generalizing basis with
  | nil =>
      simp [boolBasisAddRows, hshape]
  | cons row rest ih =>
      have hrow : row.1.length = basis.length :=
        hwidth row (by simp)
      have hrest : ∀ entry ∈ rest,
          entry.1.length = basis.length := by
        intro entry hmem
        exact hwidth entry (by simp [hmem])
      cases hinsert : boolBasisInsert basis row with
      | none =>
          simp only [boolBasisAddRows, hinsert, Option.bind_none]
          intro values hvalues hsat
          have hcontr := boolBasisInsert_none_no_solution
            basis row hshape hrow hinsert values hvalues
          exact hcontr ⟨hsat.1, hsat.2 row (by simp)⟩
      | some next =>
          obtain ⟨hnextLength, hnextShape⟩ :=
            boolBasisInsert_some_shape basis next row
              hshape hrow hinsert
          have hnextWidth : ∀ entry ∈ rest,
              entry.1.length = next.length := by
            intro entry hmem
            rw [hnextLength]
            exact hrest entry hmem
          have hspec := ih next hnextShape hnextWidth
          simp only [boolBasisAddRows, hinsert, Option.bind_some]
          cases hresult : boolBasisAddRows next rest with
          | none =>
              rw [hresult] at hspec
              intro values hvalues hsat
              have hnextSat : boolBasisSatisfied next values :=
                (boolBasisInsert_some_iff basis next row
                  hshape hrow hinsert values hvalues).2
                    ⟨hsat.1, hsat.2 row (by simp)⟩
              exact hspec values (hvalues.trans hnextLength.symm)
                ⟨hnextSat, by
                  intro entry hmem
                  exact hsat.2 entry (by simp [hmem])⟩
          | some final =>
              rw [hresult] at hspec
              rcases hspec with ⟨hfinalLength, hfinalShape, hiff⟩
              refine ⟨hfinalLength.trans hnextLength,
                hfinalShape, ?_⟩
              intro values hvalues
              have hinsertIff := boolBasisInsert_some_iff
                basis next row hshape hrow hinsert values hvalues
              have hrestIff := hiff values
                (hvalues.trans hnextLength.symm)
              rw [hrestIff, hinsertIff]
              constructor
              · rintro ⟨⟨hbasis, hrowSat⟩, hrestSat⟩
                exact ⟨hbasis, by
                  intro entry hmem
                  rcases List.mem_cons.mp hmem with rfl | hmem
                  · exact hrowSat
                  · exact hrestSat entry hmem⟩
              · rintro ⟨hbasis, hall⟩
                exact ⟨⟨hbasis, hall row (by simp)⟩, by
                  intro entry hmem
                  exact hall entry (by simp [hmem])⟩

/-- Every returned vector has the edge-table width and satisfies all
rows. -/
theorem boolSolveRows_sound (width : ℕ)
    (rows : List BoolParityRow)
    (hwidth : ∀ row ∈ rows, row.1.length = width)
    (values : List Bool)
    (hresult : boolSolveRows width rows = some values) :
    values.length = width ∧
      ∀ row ∈ rows, BoolParityRow.Satisfied row values := by
  unfold boolSolveRows at hresult
  have hspec := boolBasisAddRows_spec
    (List.replicate width none) rows
    (initialBasis_wellShaped width)
    (by simpa using hwidth)
  cases hbasis : boolBasisAddRows (List.replicate width none) rows with
  | none => simp [hbasis] at hresult
  | some basis =>
      simp [hbasis] at hresult
      cases hresult
      rw [hbasis] at hspec
      rcases hspec with ⟨hsize, _, hiff⟩
      have hvalues : (boolBasisBackSubstitute basis).length = width := by
        rw [boolBasisBackSubstitute_length, hsize]
        simp
      refine ⟨hvalues, ?_⟩
      have hsat := (hiff (boolBasisBackSubstitute basis)
        (by simpa using hvalues)).1
          (boolBasisBackSubstitute_satisfied basis)
      exact hsat.2

/-- A failed elimination run certifies that no edge-bit vector can
satisfy the full system. -/
theorem boolSolveRows_none_no_solution (width : ℕ)
    (rows : List BoolParityRow)
    (hwidth : ∀ row ∈ rows, row.1.length = width)
    (hresult : boolSolveRows width rows = none) :
    ¬∃ values : List Bool,
      values.length = width ∧
        ∀ row ∈ rows, BoolParityRow.Satisfied row values := by
  unfold boolSolveRows at hresult
  have hspec := boolBasisAddRows_spec
    (List.replicate width none) rows
    (initialBasis_wellShaped width)
    (by simpa using hwidth)
  cases hbasis : boolBasisAddRows (List.replicate width none) rows with
  | some basis => simp [hbasis] at hresult
  | none =>
      rw [hbasis] at hspec
      rintro ⟨values, hvalues, hsatisfies⟩
      exact hspec values (by simpa using hvalues)
        ⟨initialBasis_satisfied_iff width values hvalues,
          hsatisfies⟩

end SymPlGH.Algorithm.Pfaffian
