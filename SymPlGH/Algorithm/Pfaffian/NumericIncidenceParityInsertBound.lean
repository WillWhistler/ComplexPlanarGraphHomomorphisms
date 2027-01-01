module

public import SymPlGH.Algorithm.Pfaffian.NumericIncidenceParityInsertStepMachine

/-!
# Physical size of the parity insertion scan

These estimates pay for the growing emitted basis prefix. The pending
coefficient row never becomes longer, and every emitted entry is either
the input entry or one pivot cut from the pending row.
-/

@[expose] public section

namespace SymPlGH.Algorithm.Pfaffian

open SymPlGH
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

abbrev NumericIncidenceParityInsertBound.B := boolBitEncoding
open NumericIncidenceParityInsertBound
abbrev NumericIncidenceParityInsertBound.LB := listBitEncoding B
abbrev NumericIncidenceParityInsertBound.R := prodBitEncoding LB B
abbrev NumericIncidenceParityInsertBound.O := optionBitEncoding R
abbrev NumericIncidenceParityInsertBound.BS := listBitEncoding O
abbrev NumericIncidenceParityInsertBound.S := prodBitEncoding R (prodBitEncoding BS B)

private theorem boolList_size (values : List Bool) :
    LB.size values = 4 * values.length + 2 := by
  induction values with
  | nil => simp [listEncodingTokenCount]
  | cons bit rest ih =>
      simp [listBitEncoding_size, listEncodingTokenCount,
        boolBitEncoding_size] at ih ⊢
      omega

private theorem row_size (row : BoolParityRow) :
    R.size row = 8 * row.1.length + 6 := by
  rcases row with ⟨coeff, rhs⟩
  simp only [prodBitEncoding_size, boolList_size, boolBitEncoding_size]
  omega

private theorem row_size_le_of_length_le
    (first second : BoolParityRow)
    (h : first.1.length ≤ second.1.length) :
    R.size first ≤ R.size second := by
  rw [row_size, row_size]
  omega

private theorem boolInsertScanStep_row_length_le
    (state : BoolInsertScanState) (entry : Option BoolParityRow) :
    (boolInsertScanStep state entry).1.1.length ≤ state.1.1.length := by
  rcases state with ⟨⟨coeff, rhs⟩, emitted, active⟩
  cases active <;> cases entry <;>
    simp [boolInsertScanStep, boolRowXorPadded]
  all_goals split <;> simp [List.length_drop] <;> omega

private theorem boolInsertScanStep_row_size_le
    (state : BoolInsertScanState) (entry : Option BoolParityRow) :
    R.size (boolInsertScanStep state entry).1 ≤
      R.size state.1 :=
  row_size_le_of_length_le _ _
    (boolInsertScanStep_row_length_le state entry)

private theorem boolInsertScanStep_entry_size_le
    (state : BoolInsertScanState) (entry : Option BoolParityRow) :
    O.size ((boolInsertScanStep state entry).2.1.getLast?.getD none) ≤
      O.size entry + R.size state.1 + 1 := by
  rcases state with ⟨⟨coeff, rhs⟩, emitted, active⟩
  have htailTokens :
      listEncodingTokenCount B coeff.tail ≤
        listEncodingTokenCount B coeff := by
    have h := listBitEncoding_size_drop_le B coeff 1
    simpa [List.drop_one, listBitEncoding_size] using h
  cases active <;> cases entry <;>
    simp [boolInsertScanStep, row_size, boolRowXorPadded]
  all_goals first | omega | (split <;> simp <;> omega)

private theorem boolInsertScanStep_emitted_eq
    (state : BoolInsertScanState) (entry : Option BoolParityRow) :
    (boolInsertScanStep state entry).2.1 =
      state.2.1 ++
        [(boolInsertScanStep state entry).2.1.getLast?.getD none] := by
  rcases state with ⟨⟨coeff, rhs⟩, emitted, active⟩
  cases active <;> cases entry <;>
    simp [boolInsertScanStep]
  all_goals split <;> simp

private theorem basis_singleton_size (entry : Option BoolParityRow) :
    BS.size [entry] = 2 * O.size entry + 4 := by
  simp [listBitEncoding_size, listEncodingTokenCount]
  omega

private theorem boolInsertScanStep_emitted_size_le
    (state : BoolInsertScanState) (entry : Option BoolParityRow) :
    BS.size (boolInsertScanStep state entry).2.1 ≤
      BS.size state.2.1 + 2 * O.size entry +
        2 * R.size state.1 + 4 := by
  have heq := boolInsertScanStep_emitted_eq state entry
  rw [heq]
  have happend := listBitEncoding_size_append O state.2.1
    [(boolInsertScanStep state entry).2.1.getLast?.getD none]
  rw [basis_singleton_size] at happend
  have hentry := boolInsertScanStep_entry_size_le state entry
  change (listBitEncoding O).size
      (state.2.1 ++
        [(boolInsertScanStep state entry).2.1.getLast?.getD none]) ≤
      (listBitEncoding O).size state.2.1 + 2 * O.size entry +
        2 * R.size state.1 + 4
  omega

private theorem boolInsertScanFold_row_size_le
    (state : BoolInsertScanState) (entries : BoolParityBasis) :
    R.size (entries.foldl boolInsertScanStep state).1 ≤
      R.size state.1 := by
  induction entries generalizing state with
  | nil => simp
  | cons entry rest ih =>
      simp only [List.foldl_cons]
      exact (ih _).trans (boolInsertScanStep_row_size_le state entry)

private theorem basis_cons_size
    (entry : Option BoolParityRow) (rest : BoolParityBasis) :
    BS.size (entry :: rest) = BS.size rest + 2 * O.size entry + 2 := by
  simp [listBitEncoding_size, listEncodingTokenCount]
  omega

private theorem basis_append_singleton_size
    (basis : BoolParityBasis) (entry : Option BoolParityRow) :
    BS.size (basis ++ [entry]) =
      BS.size basis + 2 * O.size entry + 2 := by
  have h := listBitEncoding_size_append O basis [entry]
  rw [basis_singleton_size] at h
  change (listBitEncoding O).size (basis ++ [entry]) =
    (listBitEncoding O).size basis + 2 * O.size entry + 2
  omega

private def scanPotential (state : BoolInsertScanState) : ℕ :=
  BS.size state.2.1 +
    if state.2.2 then 2 * R.size state.1 else 0

private theorem boolInsertScanStep_potential_le
    (state : BoolInsertScanState) (entry : Option BoolParityRow) :
    scanPotential (boolInsertScanStep state entry) ≤
      scanPotential state + 2 * O.size entry + 2 := by
  rcases state with ⟨⟨coeff, rhs⟩, emitted, active⟩
  cases active with
  | false =>
      change BS.size (emitted ++ [entry]) ≤
        BS.size emitted + 2 * O.size entry + 2
      rw [basis_append_singleton_size]
  | true =>
      have htail : R.size (coeff.drop 1, rhs) ≤
          R.size (coeff, rhs) :=
        row_size_le_of_length_le _ _ (by simp)
      cases entry with
      | none =>
          by_cases hbit : coeff.head?.getD false = true
          · simp only [scanPotential, boolInsertScanStep,
              Bool.not_true, Bool.false_eq_true, ite_false,
              hbit, ite_true]
            rw [basis_append_singleton_size]
            simp only [optionBitEncoding_size_none,
              optionBitEncoding_size_some]
            omega
          · simp only [scanPotential, boolInsertScanStep,
              Bool.not_true, Bool.false_eq_true, ite_false,
              hbit]
            rw [basis_append_singleton_size]
            simp only [optionBitEncoding_size_none, ite_true]
            omega
      | some pivot =>
          have hrow :
              R.size
                  (if coeff.head?.getD false then
                    (boolRowXorPadded (coeff.drop 1) pivot.1,
                      rhs ^^ pivot.2)
                  else (coeff.drop 1, rhs)) ≤
                R.size (coeff, rhs) := by
            by_cases hbit : coeff.head?.getD false = true
            · simp only [hbit, ite_true, row_size,
                boolRowXorPadded, List.length_mapIdx]
              simp only [row_size] at htail
              omega
            · simp only [Bool.not_eq_true] at hbit
              simp only [hbit, ite_false]
              exact htail
          simp only [scanPotential, boolInsertScanStep,
            Bool.not_true, Bool.false_eq_true, ite_false,
            ite_true]
          rw [basis_append_singleton_size]
          omega

private theorem boolInsertScanFold_potential_le
    (state : BoolInsertScanState) (entries : BoolParityBasis) :
    scanPotential (entries.foldl boolInsertScanStep state) ≤
      scanPotential state + BS.size entries := by
  induction entries generalizing state with
  | nil =>
      simp [listBitEncoding_size, listEncodingTokenCount]
  | cons entry rest ih =>
      simp only [List.foldl_cons]
      have h := ih (boolInsertScanStep state entry)
      have hstep := boolInsertScanStep_potential_le state entry
      rw [basis_cons_size]
      omega

/-- A successful insertion adds at most one pivot row cut from the input
equation. This linear increment is what controls the outer row fold. -/
theorem boolInsertScan_some_size_le
    (basis : BoolParityBasis) (row : BoolParityRow)
    (result : BoolParityBasis)
    (h : boolInsertScan basis row = some result) :
    BS.size result ≤ BS.size basis + 2 * R.size row + 2 := by
  let finalState := basis.foldl boolInsertScanStep
    (row, ([], true))
  have hpotential := boolInsertScanFold_potential_le
    (row, ([], true)) basis
  have hresult : result = finalState.2.1 := by
    unfold boolInsertScan boolInsertScanFinish at h
    change (if finalState.2.2 && finalState.1.2
      then none else some finalState.2.1) = some result at h
    split at h <;> cases h
    rfl
  subst result
  have hnonnegative : BS.size finalState.2.1 ≤
      scanPotential finalState := by
    unfold scanPotential
    split <;> omega
  have hstart : scanPotential (row, ([], true)) =
      2 * R.size row + 2 := by
    simp [scanPotential, listBitEncoding_size,
      listEncodingTokenCount]
    omega
  change scanPotential finalState ≤
    scanPotential (row, ([], true)) + BS.size basis at hpotential
  rw [hstart] at hpotential
  omega

private theorem boolInsertScanFold_emitted_size_le
    (state : BoolInsertScanState) (entries : BoolParityBasis) :
    BS.size (entries.foldl boolInsertScanStep state).2.1 ≤
      BS.size state.2.1 + BS.size entries +
        entries.length * (2 * R.size state.1 + 4) := by
  induction entries generalizing state with
  | nil =>
      simp [listBitEncoding_size, listEncodingTokenCount]
  | cons entry rest ih =>
      simp only [List.foldl_cons, List.length_cons]
      have h := ih (boolInsertScanStep state entry)
      have hstep := boolInsertScanStep_emitted_size_le state entry
      have hrow := boolInsertScanStep_row_size_le state entry
      have hmul := Nat.mul_le_mul_left rest.length
        (by omega : 2 * R.size (boolInsertScanStep state entry).1 + 4 ≤
          2 * R.size state.1 + 4)
      rw [basis_cons_size]
      rw [Nat.add_mul]
      omega

private theorem scanState_size (state : BoolInsertScanState) :
    S.size state =
      2 * R.size state.1 + 2 * BS.size state.2.1 + 3 := by
  rcases state with ⟨row, emitted, active⟩
  simp only [prodBitEncoding_size, boolBitEncoding_size]
  omega

private theorem basis_length_le_size (entries : BoolParityBasis) :
    entries.length ≤ BS.size entries := by
  induction entries with
  | nil => simp [listBitEncoding_size, listEncodingTokenCount]
  | cons entry rest ih =>
      rw [basis_cons_size]
      simp only [List.length_cons]
      omega

/-- A quadratic bit envelope for every prefix state of the physical
column scan. It holds for arbitrary initial words, so the standard
threaded-list host may call the column update without shape hypotheses. -/
theorem boolInsertScanStep_prefixSizeBound :
    IntermediateStateSizeBound S O
      boolInsertScanStepProgram.run (monomialMajorant 20 2) := by
  intro initial entries consumed remaining hprefix
  let n := (inputEncoding S O).size (initial, entries)
  have hn : n = 2 * S.size initial + 1 + BS.size entries := by
    simp [n, inputEncoding]
  have hrow : R.size initial.1 ≤ n := by
    rw [scanState_size] at hn
    omega
  have hemit : BS.size initial.2.1 ≤ n := by
    rw [scanState_size] at hn
    omega
  have hentries : BS.size consumed ≤ n := by
    have hsize := listBitEncoding_size_take_le O entries consumed.length
    rw [hprefix] at hsize
    have hprefixSize :
        (listBitEncoding O).size consumed ≤
          (listBitEncoding O).size entries := by
      simpa [hprefix] using hsize
    change n = 2 * S.size initial + 1 +
      (listBitEncoding O).size entries at hn
    change (listBitEncoding O).size consumed ≤ n
    omega
  have hlength : consumed.length ≤ n :=
    (basis_length_le_size consumed).trans hentries
  have hfinalRow := boolInsertScanFold_row_size_le initial consumed
  have hfinalEmit := boolInsertScanFold_emitted_size_le initial consumed
  have hmul := Nat.mul_le_mul hlength
    (by omega : 2 * R.size initial.1 + 4 ≤ 2 * n + 4)
  simp only [stateAfter, monomialMajorant_eval,
    boolInsertScanStepProgram_run]
  change S.size (List.foldl boolInsertScanStep initial consumed) ≤
    20 * (n + 1) ^ 2
  rw [scanState_size]
  nlinarith

end SymPlGH.Algorithm.Pfaffian
