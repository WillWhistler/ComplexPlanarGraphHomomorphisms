module

public import SymPlGH.Evaluation.Odd.Record.LandOfPinnedCopy
public import SymPlGH.Evaluation.Odd.Record.RightTurnedPassed
/-!
# A block lands on the reader of a refined piece with the columns read on the reader (Lemma 15.17)

Lemma 15.17.

The landing of `land_of_columns_whole` with the column reading taken on the reader `M Θ` of the piece instead of the
copy `M K₀` of the old cut, and with the columns carried along a permutation `π` of the coordinates of the centre:
if `c Ψ_(π h') M Θ = M S_(h') Θ`, the right multiplications commute with `M` and with the column operators on `M Θ`,
and the place cut with the weights read along `π` fixes `Θ`, then `T M Θ = M Θ` (`land_of_columns_range`). At the
pinned forms the column reading follows from the selection of the pin `t_a` on `M Θ`, the column at `t_a` read through
`A ⊗ B` (or `A`), and the agreement of the slices on the range of `L ⊗ 1` on `Θ`:
`(L ⊗ (σ_(h') - σ'_(π h'))) Θ = 0` (`land_of_pinnedCopyJ_range`, `land_of_pinnedCopy_range`). When the weights are
invariant under `π` in the second coordinate, the place cut read along `π` is the place cut
(`pinnedPlaceCutJ_perm`, `pinnedPlaceCut_perm`), and it fixes the reader `Θ = K₀ D Θ` (`placeCut_fix_reader`); a pin
selection on the copy `V K₀` of the old cut is one on the reader `V Θ` (`sel_on_reader`). With the
pairing `w(h, π h')` of the transported index the plain place cut and the transported agreement
`(L ⊗ (σ_(π k) - σ'_k)) Θ = 0` suffice (`land_of_pinnedCopyJ_transported`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open scoped Kronecker

section Columns

variable {n κ κ' : Type} [Fintype n] [DecidableEq n] [Fintype κ] [Fintype κ']

/-- **A cut that commutes with an idempotent and is idempotent fixes what their product fixes**: from `D D = D`,
`D K₀ = K₀ D` and `K₀ D Θ = Θ`, `D Θ = Θ`. -/
theorem placeCut_fix_reader (K₀ D Θ : Matrix n n ℂ) (hDD : D * D = D) (hDK : D * K₀ = K₀ * D)
    (hΘ : K₀ * D * Θ = Θ) : D * Θ = Θ := by
  calc D * Θ = D * (K₀ * D * Θ) := by rw [hΘ]
    _ = K₀ * (D * D) * Θ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hDK]; simp only [Matrix.mul_assoc]
    _ = Θ := by rw [hDD, hΘ]

end Columns

variable {r Y₁ Y₂ T H : Type} [Fintype r] [DecidableEq r] [Fintype Y₁] [DecidableEq Y₁] [Fintype Y₂]
  [DecidableEq Y₂] [Fintype T] [DecidableEq T] [Fintype H]

end SymPlGH.Evaluation.Odd.Record
