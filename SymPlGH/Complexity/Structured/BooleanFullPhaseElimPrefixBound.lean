module

public import SymPlGH.Complexity.Structured.BooleanFullPhaseElimPotential

/-!
# A source-paid prefix bound for ordinary full-phase elimination

From a square, aligned physical table, every ordinary prefix stays
square and conserves the initial coordinate count across residual
variables and extracted block tags. The exact state encoding is
bounded by a fixed quadratic in the original physical table size.
This discharges the capped fold's exactness premise for well-formed
inputs; no algebraic representation of the matrix is assumed here.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Complexity.TM2ThreadedListFold

/-- Every finite run of elimination steps from a well-formed table yields a well-formed table. -/
theorem booleanFullPhaseElimPrefix_wellFormed
    (state : BooleanFullPhaseElimState)
    (hwell : BooleanFullPhaseTable.WellFormed state.1)
    (markers : List ℕ) :
    BooleanFullPhaseTable.WellFormed
      (stateAfter booleanFullPhaseElimClient.run
        state markers).1 := by
  induction markers generalizing state with
  | nil => simpa using hwell
  | cons marker markers ih =>
      change BooleanFullPhaseTable.WellFormed
        (stateAfter booleanFullPhaseElimClient.run
          (booleanFullPhaseElimClient.run
            (state, marker)) markers).1
      rw [booleanFullPhaseElimClient_run]
      exact ih (booleanFullPhaseElimStep state)
        (booleanFullPhaseElimStep_preserves_wellFormed
          state hwell)

/-- Every finite run of elimination steps preserves the coordinate potential. -/
theorem booleanFullPhaseElimPrefix_potential
    (state : BooleanFullPhaseElimState)
    (markers : List ℕ) :
    booleanFullPhaseElimPotential
      (stateAfter booleanFullPhaseElimClient.run
        state markers) =
      booleanFullPhaseElimPotential state := by
  induction markers generalizing state with
  | nil => rfl
  | cons marker markers ih =>
      change booleanFullPhaseElimPotential
        (stateAfter booleanFullPhaseElimClient.run
          (booleanFullPhaseElimClient.run
            (state, marker)) markers) = _
      rw [booleanFullPhaseElimClient_run,
        ih, booleanFullPhaseElimStep_potential]

/-- Every ordinary prefix has encoded size at most a quadratic
function of the initial physically supplied table word. -/
theorem booleanFullPhaseElimPrefix_size_le
    (table : BooleanFullPhaseBranchInput)
    (hwell : BooleanFullPhaseTable.WellFormed table)
    (markers : List ℕ) :
    booleanFullPhaseElimStateEncoding.size
      (stateAfter booleanFullPhaseElimClient.run
        (booleanFullPhaseElimInitial table) markers) ≤
      128 *
        (booleanFullPhaseBranchInputEncoding.size table + 1) ^ 2 := by
  let result := stateAfter booleanFullPhaseElimClient.run
    (booleanFullPhaseElimInitial table) markers
  let n := result.1.1.length
  let a := result.2.1.length
  let b := result.2.2.length
  let N := booleanFullPhaseBranchInputEncoding.size table
  have hwellResult :
      BooleanFullPhaseTable.WellFormed result.1 :=
    booleanFullPhaseElimPrefix_wellFormed
      (booleanFullPhaseElimInitial table)
      hwell markers
  have hsize := booleanFullPhaseElimState_size_le
    result hwellResult
  have hpot := booleanFullPhaseElimPrefix_potential
    (booleanFullPhaseElimInitial table) markers
  rw [booleanFullPhaseElimPotential_initial] at hpot
  have hcount : n + a + 2 * b = table.1.length := hpot
  have hrow := booleanMatrixRowCount_le_inputSize
    table.1
  have htable : booleanMatrixEncoding.size table.1 ≤
      N := by
    dsimp only [N]
    simp only [booleanFullPhaseBranchInputEncoding,
      booleanFullDiagonalStepInputEncoding,
      prodBitEncoding_size]
    omega
  have hn : n ≤ N := by omega
  have ha : a ≤ N := by omega
  have hb : b ≤ N := by omega
  have hn2 : n * n ≤ N * N :=
    Nat.mul_le_mul hn hn
  dsimp only [result, n, a, b, N] at *
  nlinarith [sq_nonneg (N : ℤ)]

end SymPlGH.Complexity.Structured
