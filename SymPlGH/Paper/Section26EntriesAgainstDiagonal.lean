module

public import SymPlGH.Hardness.Sorted.PumpRank

/-!
# Two steps before Lemma 26.3: entries against the diagonal; entries `0` or `ς`

Section 26.3 of the paper.

* `entries_against_diagonal` (*Entries against the diagonal*): let `P` be a real positive
  semidefinite matrix whose nonzero diagonal entries are all equal to a number `ς > 0`. Then
  every row of `P` with diagonal entry `0` is zero, and every entry of `P` has absolute value at
  most `ς`.
* `entries_zero_or_diag` (*Entries `0` or `ς`*): let `P` be a real positive semidefinite matrix
  every entry of which is `0` or `ς`, for a number `ς > 0`. Then `P` is `ς` times a direct sum of
  all-ones matrices, one for each set of equal nonzero rows, and of a zero matrix: `P(i, j) = ς`
  exactly when the row at `i` is nonzero and equal to the row at `j`, and `P(i, j) = 0`
  otherwise. If the nonzero rows of `P` have the same sum, then `P` has at most one positive
  eigenvalue.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.EntriesAgainstDiagonal

open SymPlGH.Hardness.Sorted.Channel SymPlGH.FiniteType Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Entries against the diagonal.** -/
theorem entries_against_diagonal {P : Matrix ι ι ℝ} (hP : P.PosSemidef) {ς : ℝ} (hς : 0 < ς)
    (diag : ∀ i, P i i = 0 ∨ P i i = ς) :
    (∀ i, P i i = 0 → ∀ k, P i k = 0) ∧ ∀ i j, |P i j| ≤ ς := by
  refine ⟨fun i hi k => row_zero_of_diag hP hi k, fun i j => ?_⟩
  have hsym := symm_of_posSemidef hP
  rcases diag i with hi | hi
  · rw [row_zero_of_diag hP hi j, abs_zero]; exact hς.le
  rcases diag j with hj | hj
  · rw [hsym, row_zero_of_diag hP hj i, abs_zero]; exact hς.le
  rw [abs_le]
  refine ⟨?_, le_of_diag hP hi hj⟩
  have := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hP).2 (Pi.single i 1 + Pi.single j 1)
  simp only [star_trivial, Matrix.mulVec_add, Matrix.mulVec_single_one, add_dotProduct,
    dotProduct_add, single_one_dotProduct, Matrix.col_apply] at this
  rw [hi, hj, hsym j i] at this
  linarith

/-- **Entries `0` or `ς`.** -/
theorem entries_zero_or_diag {P : Matrix ι ι ℝ} (hP : P.PosSemidef) {ς : ℝ} (hς : 0 < ς)
    (entries : ∀ i j, P i j = 0 ∨ P i j = ς) :
    (∀ i j, P i j = if P i i ≠ 0 ∧ ∀ k, P i k = P j k then ς else 0) ∧
      ((∃ b : ℝ, ∀ i, P i i ≠ 0 → ∑ k, P i k = b) →
        ∀ a c, 0 < hP.isHermitian.eigenvalues a → 0 < hP.isHermitian.eigenvalues c →
          hP.isHermitian.eigenvalues a = hP.isHermitian.eigenvalues c) := by
  have hsym := symm_of_posSemidef hP
  have diagOf : ∀ i, P i i ≠ 0 → P i i = ς := fun i h => (entries i i).resolve_left h
  refine ⟨fun i j => ?_, fun ⟨b, hb⟩ => ?_⟩
  · split_ifs with h
    · obtain ⟨hi, rows⟩ := h
      have e1 := rows i
      rw [hsym, ← e1, diagOf i hi]
    · rcases entries i j with e | e
      · exact e
      · exfalso
        apply h
        have hi : P i i ≠ 0 := by
          intro h0; rw [row_zero_of_diag hP h0 j] at e; exact hς.ne' e.symm
        have hj : P j j ≠ 0 := by
          intro h0; rw [hsym, row_zero_of_diag hP h0 i] at e; exact hς.ne' e.symm
        exact ⟨hi, row_eq_of_diag hP (diagOf i hi) (diagOf j hj) e⟩
  · have nn : ∀ i j, 0 ≤ P i j := fun i j => by rcases entries i j with e | e <;> rw [e]; exact hς.le
    have hnp : ¬ IsPump P := not_isPump_of_twoValued hP hς.ne' entries
      (b := b) (fun i hi => hb i (by rw [hi]; exact hς.ne'))
    exact eigenvalues_eq_of_not_isPump P nn hP hnp

end SymPlGH.Paper.EntriesAgainstDiagonal
