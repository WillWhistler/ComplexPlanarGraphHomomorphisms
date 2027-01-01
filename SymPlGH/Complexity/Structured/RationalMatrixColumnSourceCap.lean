module

public import SymPlGH.Complexity.Structured.RationalMatrixColumnRowBound

/-!
# Polynomial matrix-word cap for one rational column pass

The source-relative row bound and the original physical row count
give one monomial bit bound for the complete matrix after every
distinct-target elimination prefix. This bound concerns one column;
successive columns require a separate global coefficient bound.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Complexity.TM2ThreadedListFold

abbrev RationalMatrixColumnSourceCap.QL := listBitEncoding ratBitEncoding
open RationalMatrixColumnSourceCap
abbrev RationalMatrixColumnSourceCap.QLL := listBitEncoding QL

/-- Every distinct-target elimination prefix has matrix size polynomially bounded in the size of
    the original matrix. -/
theorem rationalMatrixEliminationFold_sourceCap :
    ∃ constant exponent : ℕ,
      ∀ (original : List (List ℚ))
        (column source : ℕ) (targets : List ℕ)
        (_hsource : source < original.length)
        (_hTargets : ∀ target ∈ targets,
          target < original.length ∧
          column < (original[target]?.getD []).length ∧
          target ≠ source)
        (_hNodup : targets.Nodup),
      QLL.size
        (foldWords rationalMatrixEliminationStepProgram.run
          (((column, source), original), targets)).2 ≤
        constant * (QLL.size original + 1) ^ exponent := by
  obtain ⟨constant, exponent, hmatrix⟩ :=
    rationalMatrixEliminationFold_matrix_bound
  refine ⟨2 * (constant + 3), exponent + 2, ?_⟩
  intro original column source targets hsource hTargets hNodup
  let S := QLL.size original
  let B := S + 1
  let P := B ^ (exponent + 1)
  have hB : 1 ≤ B := by dsimp [B]; omega
  have hcount : original.length ≤ B := by
    have h := rationalMatrixRowCount_le_size original
    change original.length ≤ S at h
    change original.length ≤ S + 1
    omega
  have hpow : B ^ exponent ≤ P := by
    dsimp [P]
    rw [pow_succ]
    simpa only [mul_one] using
      Nat.mul_le_mul_left (B ^ exponent) hB
  have hbase : B ≤ P := by
    dsimp [P]
    rw [pow_succ]
    have hone : 1 ≤ B ^ exponent :=
      Nat.one_le_pow exponent B hB
    simpa only [one_mul] using
      Nat.mul_le_mul_right B hone
  have hS : S ≤ P := by
    have hSB : S ≤ B := by dsimp [B]; omega
    exact hSB.trans hbase
  have hmax : max S (constant * B ^ exponent) ≤
      (constant + 1) * P := by
    apply max_le
    · nlinarith [hS]
    · nlinarith [hpow]
  have hP : 1 ≤ P :=
    Nat.one_le_pow (exponent + 1) B hB
  have hentry :
      max S (constant * B ^ exponent) + 1 ≤
        (constant + 2) * P := by
    nlinarith [hmax, hP]
  have hproduct :
      original.length *
          (max S (constant * B ^ exponent) + 1) ≤
        (constant + 2) * B ^ (exponent + 2) := by
    calc
      original.length *
          (max S (constant * B ^ exponent) + 1) ≤
        B * ((constant + 2) * P) :=
          Nat.mul_le_mul hcount hentry
      _ = (constant + 2) * B ^ (exponent + 2) := by
        dsimp [P]
        rw [show exponent + 2 = (exponent + 1) + 1 by omega,
          pow_succ]
        ring
  have hfinalPow : 1 ≤ B ^ (exponent + 2) :=
    Nat.one_le_pow (exponent + 2) B hB
  calc
    QLL.size
        (foldWords rationalMatrixEliminationStepProgram.run
          (((column, source), original), targets)).2 ≤
      2 * (original.length *
        (max S (constant * B ^ exponent) + 1) + 1) := by
          simpa [S, B] using
            hmatrix original column source targets hsource
              hTargets hNodup
    _ ≤ (2 * (constant + 3)) *
          B ^ (exponent + 2) := by
      nlinarith [hproduct, hfinalPow]

/-- The same monomial bounds every prefix of a fixed physical
target list; no target can be processed twice. -/
theorem rationalMatrixEliminationFold_prefix_sourceCap :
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
      QLL.size
        (stateAfter rationalMatrixEliminationStepProgram.run
          ((column, source), original) consumed).2 ≤
        constant * (QLL.size original + 1) ^ exponent := by
  obtain ⟨constant, exponent, hcap⟩ :=
    rationalMatrixEliminationFold_sourceCap
  refine ⟨constant, exponent, ?_⟩
  intro original column source targets hsource hTargets hNodup
    consumed remaining hsplit
  have hconsumedTargets : ∀ target ∈ consumed,
      target < original.length ∧
      column < (original[target]?.getD []).length ∧
      target ≠ source := by
    intro target htarget
    exact hTargets target (by rw [hsplit]; simp [htarget])
  have hconsumedNodup : consumed.Nodup := by
    rw [hsplit] at hNodup
    exact hNodup.of_append_left
  change QLL.size
      (foldWords rationalMatrixEliminationStepProgram.run
        (((column, source), original), consumed)).2 ≤ _
  exact hcap original column source consumed hsource
    hconsumedTargets hconsumedNodup

end SymPlGH.Complexity.Structured
