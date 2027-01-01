module

public import SymPlGH.Complexity.Structured.RationalPrintedInequalityOracleProgram

/-!
# Correctness of the printed-inequality candidate oracle

The physical scanner returns `none` exactly when every printed row
accepts the supplied rational candidate under the row program's
default-zero convention for missing coordinates.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Complexity.Structured

/-- The candidate oracle returns `none` exactly when all physically
printed inequality rows pass their exact rational test. -/
theorem rationalPrintedInequalityOracleProgram_none_iff
    (rows : List (List ℤ × ℚ)) (vector : List ℚ) :
    rationalPrintedInequalityOracleProgram.run
        (rows, vector) = none ↔
      ∀ row ∈ rows,
        rationalDotProductProgram.run
          (row.1.map fun value : ℤ => (value : ℚ), vector) ≤
            row.2 := by
  rw [rationalPrintedInequalityOracleProgram_run]
  let checks := rows.map fun row =>
    rationalPrintedInequalityCheckProgram.run (row, vector)
  have hnone :
      rows[checks.idxOf false]? = none ↔
        false ∉ checks := by
    rw [List.getElem?_eq_none_iff]
    have hlength : checks.length = rows.length := by
      simp [checks]
    rw [← hlength]
    have hle := List.idxOf_le_length
      (l := checks) (a := false)
    constructor
    · intro hge
      exact List.idxOf_eq_length_iff.mp
        (Nat.le_antisymm hle hge)
    · intro hnot
      exact le_of_eq
        (List.idxOf_eq_length_iff.mpr hnot).symm
  change rows[checks.idxOf false]? = none ↔ _
  rw [hnone]
  constructor
  · intro h row hmem
    rcases row with ⟨coefficients, rhs⟩
    have hnot :
        rationalPrintedInequalityCheckProgram.run
            ((coefficients, rhs), vector) ≠ false := by
      intro hfalse
      apply h
      exact List.mem_map.mpr
        ⟨(coefficients, rhs), hmem, hfalse⟩
    have htrue :
        rationalPrintedInequalityCheckProgram.run
            ((coefficients, rhs), vector) = true := by
      cases hvalue :
          rationalPrintedInequalityCheckProgram.run
            ((coefficients, rhs), vector) with
      | false => exact False.elim (hnot hvalue)
      | true => rfl
    simpa only [rationalPrintedInequalityCheckProgram_run,
      decide_eq_true_eq] using htrue
  · intro h hfalse
    obtain ⟨row, hmem, hcheck⟩ :=
      List.mem_map.mp hfalse
    rcases row with ⟨coefficients, rhs⟩
    have hpass := h (coefficients, rhs) hmem
    rw [rationalPrintedInequalityCheckProgram_run] at hcheck
    exact (decide_eq_false_iff_not.mp hcheck) hpass

/-- A returned row belongs to the physical source and strictly
rejects the supplied rational candidate. -/
theorem rationalPrintedInequalityOracleProgram_some
    (rows : List (List ℤ × ℚ)) (vector : List ℚ)
    (row : List ℤ × ℚ)
    (h : rationalPrintedInequalityOracleProgram.run
        (rows, vector) = some row) :
    row ∈ rows ∧
      row.2 < rationalDotProductProgram.run
        (row.1.map fun value : ℤ => (value : ℚ), vector) := by
  let checks := rows.map fun entry =>
    rationalPrintedInequalityCheckProgram.run
      (entry, vector)
  let index := checks.idxOf false
  have hrow : rows[index]? = some row := by
    simpa only [rationalPrintedInequalityOracleProgram_run]
      using h
  have hmem : row ∈ rows :=
    List.mem_iff_getElem?.mpr ⟨index, hrow⟩
  have hfalseMem : false ∈ checks := by
    by_contra hnot
    have hlast : index = rows.length := by
      rw [show index = checks.length from
        List.idxOf_eq_length_iff.mpr hnot]
      simp [checks]
    rw [hlast, List.getElem?_length] at hrow
    cases hrow
  have hcheck :
      rationalPrintedInequalityCheckProgram.run
          (row, vector) = false := by
    have hfirst := List.getElem?_idxOf hfalseMem
    change checks[index]? = some false at hfirst
    rw [show checks[index]? =
        Option.map
          (fun entry =>
            rationalPrintedInequalityCheckProgram.run
              (entry, vector)) rows[index]? by
          simp [checks]] at hfirst
    rw [hrow] at hfirst
    exact Option.some.inj hfirst
  rcases row with ⟨coefficients, rhs⟩
  constructor
  · exact hmem
  · rw [rationalPrintedInequalityCheckProgram_run] at hcheck
    exact lt_of_not_ge
      (decide_eq_false_iff_not.mp hcheck)

end SymPlGH.Bridge
