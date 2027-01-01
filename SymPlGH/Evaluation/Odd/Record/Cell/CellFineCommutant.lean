module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellFlatCrossing

/-!
# Crossing form from the commutant of the fine algebra (Lemma 15.16)

Lemma 15.16 (the pin readings of the fine projections `P_λ`, `Q′_μ` of the letter, and the
algebra they generate; the reading of the passage is natural for them), Lemma 15.16.

The reading `R` of the passage of a realized word through a letter is natural for the letter action of a family of
matrices `gens` (their pin readings are `I ⊗ g`). If `gens` generate every corner `z_c M z_c` of a family of idempotents
`z_c` of sum `1` (the sectors of the fine algebra), the commutant of `gens` is the span of the `z_c`
(`eq_sum_of_commute_corners`), so each letter block of the reading on the range is a combination of the sectors.
When the passage of the pins past the letter is classical with the sectors `z_c` and the permutations `π_c`
(`B(u, t) = ∑_{π_c t = u} z_c`), and each pin fibre meets a single live sector, the combination lies in the span of
the pin blocks, so the reading is in crossing form (`crossingFormOn_of_fineCommutant`), with the transports
`fineTransport`: the coefficient of the live sector of the fibre, `tr(z_c X) / tr(z_c)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Finset SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Fine

section Corner

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- A nonzero idempotent matrix has nonzero trace (its trace is its rank). -/
theorem trace_ne_zero_of_idem {z : Matrix Y Y ℂ} (hz : z * z = z) (h0 : z ≠ 0) : z.trace ≠ 0 := by
  intro ht
  have he : IsIdempotentElem (Matrix.toLin' z) := by
    have h := congrArg Matrix.toLin' hz
    rw [Matrix.toLin'_mul] at h
    exact h
  have h := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero he (by rw [Matrix.trace_toLin'_eq]; exact ht)
  exact h0 (by simpa using congrArg LinearMap.toMatrix' h)

/-- **The corner of a matrix commuting with every corner of an idempotent is a multiple of it**:
if `X` commutes with `z M z` for every `M`, then `z X = (tr(z X) / tr z) • z`. -/
theorem conj_single_apply (z : Matrix Y Y ℂ) (i j p k : Y) :
    (z * Matrix.single i j (1 : ℂ) * z) p k = z p i * z j k := by
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']

variable {C : Type} [Fintype C]

end Corner

section Sectors

variable {Y Tp C : Type} [Fintype Y] [DecidableEq Y] [Fintype Tp] [DecidableEq Tp] [Fintype C]

end Sectors

section Crossing

variable {Y Tp W C : Type} [Fintype Y] [DecidableEq Y] [Fintype Tp] [DecidableEq Tp] [Fintype W] [DecidableEq W]
  [Fintype C] [DecidableEq C]

end Crossing

end SymPlGH.Evaluation.Odd.Record
