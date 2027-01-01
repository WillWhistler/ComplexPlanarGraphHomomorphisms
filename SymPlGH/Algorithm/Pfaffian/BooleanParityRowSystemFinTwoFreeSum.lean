module

public import SymPlGH.Algorithm.Pfaffian.BooleanParityRowSystemFreeAssignmentEquiv

/-!
# Boolean parity solution sums in the CSP assignment format

A Boolean CSP assignment uses `Fin 2` at every variable, whereas the
parity machine prints Boolean words. The finite-domain equivalence
preserves the restricted sum exactly, including the empty variable
set.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open scoped Classical BigOperators

private theorem finTwoEquiv_isOne (bit : Fin 2) :
    finTwoEquiv bit = decide (bit = 1) := by
  fin_cases bit <;> decide

/-- Reindex an affine-support sum over CSP assignments by free
Boolean variables. -/
theorem boolBasisAddRows_sum_finTwo_over_free
    {K : Type*} [AddCommMonoid K]
    (width : ℕ) (rows : List BoolParityRow)
    (hwidth : ∀ row ∈ rows, row.1.length = width)
    (basis : BoolParityBasis)
    (hresult : boolBasisAddRows (List.replicate width none) rows =
      some basis)
    (weight : (Fin width → Fin 2) → K) :
    (∑ assignment : Fin width → Fin 2,
      if ∀ row ∈ rows,
          BoolParityRow.Satisfied row
            (List.ofFn fun vertex =>
              decide (assignment vertex = 1))
      then weight assignment else 0) =
    ∑ free : Fin (boolBasisFreeCount basis) → Bool,
      weight (fun vertex => finTwoEquiv.symm
        ((boolBasisAddRowsFreeAssignmentEquiv width rows hwidth
          basis hresult free).val vertex)) := by
  classical
  let binary : (Fin width → Fin 2) ≃ (Fin width → Bool) :=
    Equiv.piCongrRight fun _ => finTwoEquiv
  calc
    _ = ∑ bits : Fin width → Bool,
      if ∀ row ∈ rows,
          BoolParityRow.Satisfied row (List.ofFn bits)
      then weight (fun vertex => finTwoEquiv.symm (bits vertex))
      else 0 := by
        apply Fintype.sum_equiv binary
        intro assignment
        have hbits :
            (fun vertex : Fin width =>
              decide (assignment vertex = 1)) =
              binary assignment := by
          funext vertex
          simp [binary, finTwoEquiv_isOne]
        apply ite_congr
        · apply propext
          rw [hbits]
        · intro _
          congr 1
          funext vertex
          simp [binary]
        · intro _
          rfl
    _ = _ :=
      boolBasisAddRows_sum_over_free width rows hwidth basis
        hresult (fun bits =>
          weight (fun vertex => finTwoEquiv.symm (bits vertex)))

end SymPlGH.Algorithm.Pfaffian
