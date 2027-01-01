module

public import SymPlGH.Algorithm.Pfaffian.NumericIncidenceParityArithmeticMachine

/-!
# Left-to-right scan for triangular parity-basis insertion

The scan is the form compiled by the standard threaded-list host. Its
pending equation is shortened by one coefficient at each active step;
once an empty basis slot receives the pivot, the remaining entries are
copied unchanged. The exact-width theorem relates this scan to the
recursive semantic elimination algorithm.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

/-- Pending row, emitted basis prefix, and whether elimination remains
active. -/
abbrev BoolInsertScanState :=
  BoolParityRow × (BoolParityBasis × Bool)

/-- One column of Boolean triangular insertion. -/
def boolInsertScanStep
    (state : BoolInsertScanState)
    (entry : Option BoolParityRow) : BoolInsertScanState :=
  let row := state.1
  let emitted := state.2.1
  if !state.2.2 then
    (row, (emitted ++ [entry], false))
  else
    let bit := row.1.head?.getD false
    let tail := row.1.drop 1
    match entry with
    | none =>
        if bit then
          ((tail, row.2), (emitted ++ [some (tail, row.2)], false))
        else
          ((tail, row.2), (emitted ++ [none], true))
    | some pivot =>
        let nextRow :=
          if bit then
            (boolRowXorPadded tail pivot.1, row.2 ^^ pivot.2)
          else (tail, row.2)
        (nextRow, (emitted ++ [some pivot], true))

/-- Failed residual target gives an inconsistent zero row. -/
def boolInsertScanFinish (state : BoolInsertScanState) :
    Option BoolParityBasis :=
  if state.2.2 && state.1.2 then none else some state.2.1

/-- A total left-to-right scan of an arbitrary basis word. -/
def boolInsertScan (basis : BoolParityBasis)
    (row : BoolParityRow) : Option BoolParityBasis :=
  boolInsertScanFinish
    (basis.foldl boolInsertScanStep (row, ([], true)))

private theorem boolInsertScanStep_inactive
    (row : BoolParityRow) (emitted : BoolParityBasis)
    (entry : Option BoolParityRow) :
    boolInsertScanStep (row, (emitted, false)) entry =
      (row, (emitted ++ [entry], false)) := by
  rfl

private theorem boolInsertScanFold_inactive
    (row : BoolParityRow) (emitted basis : BoolParityBasis) :
    basis.foldl boolInsertScanStep (row, (emitted, false)) =
      (row, (emitted ++ basis, false)) := by
  induction basis generalizing emitted with
  | nil => simp
  | cons entry rest ih =>
      simp only [List.foldl_cons, boolInsertScanStep_inactive]
      rw [ih]
      simp [List.append_assoc]

/-- At exact width, the physical left-to-right scan is the recursive
triangular insertion algorithm, modulo an already emitted prefix. -/
private theorem boolInsertScanFold_correct
    (basis emitted : BoolParityBasis) (row : BoolParityRow)
    (hshape : boolBasisWellShaped basis)
    (hlength : row.1.length = basis.length) :
    boolInsertScanFinish
        (basis.foldl boolInsertScanStep (row, (emitted, true))) =
      (boolBasisInsert basis row).map (emitted ++ ·) := by
  induction basis generalizing row emitted with
  | nil =>
      rcases row with ⟨coeff, rhs⟩
      cases coeff with
      | nil =>
          cases rhs <;>
            simp [boolInsertScanFinish, boolBasisInsert]
      | cons head tail => simp at hlength
  | cons entry rest ih =>
      rcases row with ⟨coeff, rhs⟩
      cases coeff with
      | nil => simp at hlength
      | cons head tail =>
          have htail : tail.length = rest.length := by simpa using hlength
          cases entry with
          | none =>
              have hrest : boolBasisWellShaped rest := hshape
              cases head with
              | false =>
                  change boolInsertScanFinish
                      (rest.foldl boolInsertScanStep
                        ((tail, rhs), (emitted ++ [none], true))) = _
                  rw [ih (emitted ++ [none]) (tail, rhs) hrest htail]
                  simp [boolBasisInsert, List.append_assoc,
                    Option.map_map, Function.comp_def]
              | true =>
                  change boolInsertScanFinish
                      (rest.foldl boolInsertScanStep
                        ((tail, rhs),
                          (emitted ++ [some (tail, rhs)], false))) = _
                  rw [boolInsertScanFold_inactive]
                  simp [boolInsertScanFinish, boolBasisInsert,
                    List.append_assoc]
          | some pivot =>
              have hpair : pivot.1.length = rest.length ∧
                  boolBasisWellShaped rest := by
                simpa [boolBasisWellShaped] using hshape
              have hpivot := hpair.1
              have hrest := hpair.2
              cases head with
              | false =>
                  change boolInsertScanFinish
                      (rest.foldl boolInsertScanStep
                        ((tail, rhs),
                          (emitted ++ [some pivot], true))) = _
                  rw [ih (emitted ++ [some pivot]) (tail, rhs)
                    hrest htail]
                  simp [boolBasisInsert, List.append_assoc,
                    Option.map_map, Function.comp_def]
              | true =>
                  have hxor : (boolRowXorPadded tail pivot.1).length =
                      rest.length := by
                    simp [boolRowXorPadded, htail]
                  change boolInsertScanFinish
                      (rest.foldl boolInsertScanStep
                        ((boolRowXorPadded tail pivot.1,
                            rhs ^^ pivot.2),
                          (emitted ++ [some pivot], true))) = _
                  rw [ih (emitted ++ [some pivot])
                    (boolRowXorPadded tail pivot.1, rhs ^^ pivot.2)
                    hrest hxor]
                  rw [boolRowXorPadded_eq_boolRowXor tail pivot.1
                    (htail.trans hpivot.symm)]
                  simp [boolBasisInsert, List.append_assoc,
                    Option.map_map, Function.comp_def]

/-- The scan is extensionally exact on every well-shaped basis and
matching coefficient row. -/
theorem boolInsertScan_eq_basisInsert
    (basis : BoolParityBasis) (row : BoolParityRow)
    (hshape : boolBasisWellShaped basis)
    (hlength : row.1.length = basis.length) :
    boolInsertScan basis row = boolBasisInsert basis row := by
  simpa [boolInsertScan] using
    boolInsertScanFold_correct basis [] row hshape hlength

end SymPlGH.Algorithm.Pfaffian
