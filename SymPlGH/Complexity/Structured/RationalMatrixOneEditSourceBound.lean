module

public import SymPlGH.Complexity.Structured.RationalListAxpyInputBound

/-!
# Original-matrix bound for one rational target-row edit

A target coefficient, source row and target row all come from the
same framed matrix. The costed negation and row-addition machines
therefore give one polynomial output-row bound in that complete
matrix word.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

/-- One target-row edit by a source row of the same matrix has output size polynomially bounded in
    the matrix size. -/
theorem rational_matrix_one_edit_source_bound :
    ∃ constant exponent : ℕ,
      ∀ (rows : List (List ℚ))
        (source target column : ℕ)
        (hsource : source < rows.length)
        (htarget : target < rows.length)
        (hcolumn : column < rows[target].length),
      (listBitEncoding ratBitEncoding).size
          (rationalListAxpyProgram.run
            ((-rows[target][column], rows[source]),
              rows[target])) ≤
        constant *
          ((listBitEncoding
            (listBitEncoding ratBitEncoding)).size rows + 1) ^
            exponent := by
  obtain ⟨negConstant, negExponent, hneg⟩ :=
    rational_matrix_neg_cell_source_bound
  obtain ⟨addConstant, addExponent, hadd⟩ :=
    rationalListAxpyProgram_commonInputBound
  refine ⟨addConstant * (negConstant + 2) ^ addExponent,
    (negExponent + 1) * addExponent, ?_⟩
  intro rows source target column hsource htarget hcolumn
  let S := (listBitEncoding
    (listBitEncoding ratBitEncoding)).size rows
  let B := S + 1
  let T := negConstant * B ^ negExponent + S
  have hbase : 1 ≤ B := by dsimp [B]; omega
  have hsourceSize :
      (listBitEncoding ratBitEncoding).size rows[source] ≤
        T := by
    have h := rationalMatrixRowSize_le rows source hsource
    dsimp [T, S]
    omega
  have htargetSize :
      (listBitEncoding ratBitEncoding).size rows[target] ≤
        T := by
    have h := rationalMatrixRowSize_le rows target htarget
    dsimp [T, S]
    omega
  have hscalar : ratBitEncoding.size
      (-rows[target][column]) ≤ T := by
    have h := hneg rows target column htarget hcolumn
    dsimp [T, B, S]
    omega
  have hrow := hadd (-rows[target][column]) rows[source]
    rows[target] T hscalar hsourceSize htargetSize
  have hpow0 : B ^ negExponent ≤
      B ^ (negExponent + 1) := by
    rw [pow_succ]
    simpa only [mul_one] using
      Nat.mul_le_mul_left (B ^ negExponent) hbase
  have hpow1 : B ≤ B ^ (negExponent + 1) := by
    rw [pow_succ]
    have hone : 1 ≤ B ^ negExponent :=
      Nat.one_le_pow negExponent B hbase
    simpa only [one_mul] using
      Nat.mul_le_mul_right B hone
  have hT : T + 1 ≤
      (negConstant + 2) * B ^ (negExponent + 1) := by
    calc
      T + 1 = negConstant * B ^ negExponent + B := by
        dsimp [T, B]
        omega
      _ ≤ negConstant * B ^ (negExponent + 1) +
          B ^ (negExponent + 1) :=
        Nat.add_le_add
          (Nat.mul_le_mul_left negConstant hpow0) hpow1
      _ ≤ (negConstant + 2) * B ^ (negExponent + 1) := by
        nlinarith [Nat.zero_le (B ^ (negExponent + 1))]
  calc
    (listBitEncoding ratBitEncoding).size
        (rationalListAxpyProgram.run
          ((-rows[target][column], rows[source]),
            rows[target])) ≤
      addConstant * (T + 1) ^ addExponent := hrow
    _ ≤ addConstant *
          ((negConstant + 2) *
            B ^ (negExponent + 1)) ^ addExponent :=
      Nat.mul_le_mul_left addConstant
        (Nat.pow_le_pow_left hT addExponent)
    _ = (addConstant * (negConstant + 2) ^ addExponent) *
          B ^ ((negExponent + 1) * addExponent) := by
      rw [mul_pow, ← pow_mul]
      ring

end SymPlGH.Complexity.Structured
