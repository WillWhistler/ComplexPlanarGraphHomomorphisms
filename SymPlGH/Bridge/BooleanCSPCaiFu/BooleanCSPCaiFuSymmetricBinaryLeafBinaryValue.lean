module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSymmetricBinaryLeafValue

/-! # Exact local value of two named unary leaves on a binary row -/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Problem.GraphMatrix
open scoped Classical BigOperators

/-- The unary row with label `1` on `site` has weight `scalar` when the site is assigned `0`, and
    `scalar * b` otherwise. -/
theorem caiFuBinaryNamedUnaryRow_weightAt
    (P : Presentation 2) (x y z scalar b : P.K)
    (variableCount : ℕ) (site : ℕ) (hsite : site < variableCount)
    (assignment : Fin variableCount → Fin 2) :
    ({ label := 1, scope := [site] } : RawConstraint).weightAt
      (caiFuBinaryNamedUnaryLanguage x y z scalar b)
      variableCount assignment =
        scalar * (if assignment ⟨site, hsite⟩ = 0 then 1 else b) := by
  let row : RawConstraint := { label := 1, scope := [site] }
  have hrow : row.WellFormed
      (caiFuBinaryNamedUnaryLanguage x y z scalar b).toIndexedArityFamily
      variableCount := by
    refine ⟨?_, ?_, ?_⟩
    · change 1 < 2; decide
    · rfl
    · intro value hv
      have : value = site := by simpa [row] using hv
      subst value
      exact hsite
  rw [RawConstraint.weightAt_checked _ _ row hrow assignment]
  change scalar * (if assignment ⟨site, hsite⟩ = 0 then 1 else b) = _
  rfl

/-- The raw binary row and its two printed named unary leaves obey
any supplied four-entry table identity. -/
theorem caiFuBinaryNamedUnary_binaryRow_weight
    (P : Presentation 2)
    (sourceM : Fin 2 → Fin 2 → P.K)
    (x y z scalar b scale : P.K)
    (htable : ∀ first second : Fin 2,
      caiFuSymmetricBinaryMatrix x y z first second *
        (scalar * (if first = 0 then 1 else b)) *
        (scalar * (if second = 0 then 1 else b)) =
      scale * sourceM first second)
    (variableCount : ℕ) (item : RawConstraint)
    (hitem : item.WellFormed
      (matrixLanguage sourceM).toIndexedArityFamily variableCount)
    (assignment : Fin variableCount → Fin 2) :
    item.weightAt
        (caiFuBinaryNamedUnaryLanguage x y z scalar b)
        variableCount assignment *
      ((caiFuBinarySelectedUnaryRows 1 item).map fun row =>
        row.weightAt
          (caiFuBinaryNamedUnaryLanguage x y z scalar b)
          variableCount assignment).prod =
      scale * item.weightAt (matrixLanguage sourceM)
        variableCount assignment := by
  have hlength : item.scope.length = 2 := by
    simpa [matrixLanguage] using hitem.scopeLength
  obtain ⟨a, c, hscope⟩ := List.length_eq_two.mp hlength
  have hlabel : item.label = 0 := by
    have hlt := hitem.label_lt
    simp [matrixLanguage] at hlt
    omega
  cases item with
  | mk label scope =>
    dsimp at hscope hlabel
    subst label
    subst scope
    have ha : a < variableCount := hitem.variables_lt a (by simp)
    have hc : c < variableCount := hitem.variables_lt c (by simp)
    have htarget : ({ label := 0, scope := [a, c] } : RawConstraint).WellFormed
        (caiFuBinaryNamedUnaryLanguage x y z scalar b).toIndexedArityFamily
        variableCount := by
      refine ⟨?_, ?_, ?_⟩
      · change 0 < 2; decide
      · rfl
      · intro value hv
        have hv' : value = a ∨ value = c := by simpa using hv
        rcases hv' with rfl | rfl
        · exact ha
        · exact hc
    simp only [caiFuBinarySelectedUnaryRows, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [caiFuBinaryNamedUnaryRow_weightAt P x y z scalar b variableCount a ha assignment,
      caiFuBinaryNamedUnaryRow_weightAt P x y z scalar b variableCount c hc assignment,
      RawConstraint.weightAt_checked
        (caiFuBinaryNamedUnaryLanguage x y z scalar b)
        variableCount { label := 0, scope := [a, c] } htarget assignment,
      RawConstraint.weightAt_checked
        (matrixLanguage sourceM)
        variableCount { label := 0, scope := [a, c] } hitem assignment]
    let first := assignment ⟨a, ha⟩
    let second := assignment ⟨c, hc⟩
    have htargetBits :
        (fun port : Fin 2 => assignment
          (Encoding.Table.boundedEntry [a, c]
            htarget.scopeLength htarget.variables_lt port)) =
        ![first, second] := by
      funext port
      fin_cases port <;>
        simp [first, second, Encoding.Table.boundedEntry,
          Encoding.Table.entry]
    have hsourceBits :
        (fun port : Fin 2 => assignment
          (Encoding.Table.boundedEntry [a, c]
            hitem.scopeLength hitem.variables_lt port)) =
        ![first, second] := by
      funext port
      fin_cases port <;>
        simp [first, second, Encoding.Table.boundedEntry,
          Encoding.Table.entry]
    change caiFuSymmetricBinaryMatrix x y z
        ((fun port : Fin 2 => assignment
          (Encoding.Table.boundedEntry [a, c]
            htarget.scopeLength htarget.variables_lt port)) 0)
        ((fun port : Fin 2 => assignment
          (Encoding.Table.boundedEntry [a, c]
            htarget.scopeLength htarget.variables_lt port)) 1) *
      ((scalar * (if first = 0 then 1 else b)) *
        (scalar * (if second = 0 then 1 else b))) =
      scale * sourceM
        ((fun port : Fin 2 => assignment
          (Encoding.Table.boundedEntry [a, c]
            hitem.scopeLength hitem.variables_lt port)) 0)
        ((fun port : Fin 2 => assignment
          (Encoding.Table.boundedEntry [a, c]
            hitem.scopeLength hitem.variables_lt port)) 1)
    rw [htargetBits, hsourceBits]
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_assoc] using
      htable first second

end SymPlGH.Bridge
