module

public import SymPlGH.Complexity.Structured.RationalMatrixColumnSourceCap

/-!
# Initial-state cap for one rational column pass

The elimination fold retains its column and source-row control.
Its matrix-word bound therefore lifts to the complete framed state
read by the capped physical fold.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Complexity.TM2ThreadedListFold

abbrev RationalMatrixColumnStateCap.QL := listBitEncoding ratBitEncoding
open RationalMatrixColumnStateCap
abbrev RationalMatrixColumnStateCap.QLL := listBitEncoding QL
abbrev RationalMatrixColumnStateCap.N := natBitEncoding
abbrev RationalMatrixColumnStateCap.Control := prodBitEncoding N N
abbrev RationalMatrixColumnStateCap.State := prodBitEncoding Control QLL

/-- Every prefix of a column elimination pass has state size polynomially bounded in the size of
    the initial state. -/
theorem rationalMatrixEliminationFold_prefix_stateCap :
    ∃ constant exponent : ℕ,
      ∀ (original : List (List ℚ))
        (column source : ℕ) (targets : List ℕ)
        (_hsource : source < original.length)
        (_hTargets : ∀ target ∈ targets,
          target < original.length ∧
          column < (original[target]?.getD []).length ∧
          target ≠ source)
        (_hNodup : targets.Nodup)
        (consumed remaining : List ℕ)
        (_hsplit : targets = consumed ++ remaining),
      State.size
        (stateAfter rationalMatrixEliminationStepProgram.run
          ((column, source), original) consumed) ≤
        constant *
          (State.size ((column, source), original) + 1) ^
            exponent := by
  obtain ⟨constant, exponent, hmatrix⟩ :=
    rationalMatrixEliminationFold_prefix_sourceCap
  refine ⟨constant + 1, exponent + 1, ?_⟩
  intro original column source targets hsource hTargets hNodup
    consumed remaining hsplit
  let current := stateAfter
    rationalMatrixEliminationStepProgram.run
      ((column, source), original) consumed
  let T := State.size ((column, source), original)
  let S := QLL.size original
  let B := T + 1
  have hcontrol : current.1 = (column, source) := by
    change (foldWords rationalMatrixEliminationStepProgram.run
      (((column, source), original), consumed)).1 = _
    exact rationalMatrixEliminationFold_control
      column source original consumed
  have hmatrix' : QLL.size current.2 ≤
      constant * (S + 1) ^ exponent := by
    simpa [current, S] using
      hmatrix original column source targets hsource hTargets
        hNodup consumed remaining hsplit
  have hsourceSize : S ≤ T := by
    dsimp [S, T, State]
    simp only [prodBitEncoding_size]
    omega
  have hsourceControl : 2 * Control.size (column, source) + 1 ≤
      T := by
    dsimp [T, State]
    simp only [prodBitEncoding_size]
    omega
  have hB : 1 ≤ B := by dsimp [B]; omega
  have hmatrixBase : S + 1 ≤ B := by
    dsimp [B]
    omega
  have hpow : (S + 1) ^ exponent ≤
      B ^ exponent :=
    Nat.pow_le_pow_left hmatrixBase exponent
  have hpowNext : B ^ exponent ≤ B ^ (exponent + 1) := by
    rw [pow_succ]
    simpa only [mul_one] using
      Nat.mul_le_mul_left (B ^ exponent) hB
  have hT : T ≤ B ^ (exponent + 1) := by
    have hbase : B ≤ B ^ (exponent + 1) := by
      rw [pow_succ]
      have hone : 1 ≤ B ^ exponent :=
        Nat.one_le_pow exponent B hB
      simpa only [one_mul] using
        Nat.mul_le_mul_right B hone
    have hTB : T ≤ B := by dsimp [B]; omega
    exact hTB.trans hbase
  have hcurrentSize : State.size current ≤
      T + constant * (S + 1) ^ exponent := by
    rw [show State.size current =
      2 * Control.size current.1 + 1 +
        QLL.size current.2 from
          prodBitEncoding_size Control QLL current]
    rw [hcontrol]
    omega
  have hfinal : State.size current ≤
      (constant + 1) * B ^ (exponent + 1) := by
    calc
      State.size current ≤
        T + constant * (S + 1) ^ exponent :=
          hcurrentSize
      _ ≤ T + constant * B ^ (exponent + 1) := by
        exact Nat.add_le_add_left
          (Nat.mul_le_mul_left constant
            (hpow.trans hpowNext)) T
      _ ≤ (constant + 1) * B ^ (exponent + 1) := by
        nlinarith [hT]
  simpa [current, B, T] using hfinal

end SymPlGH.Complexity.Structured
