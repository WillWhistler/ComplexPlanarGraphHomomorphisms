module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedCopyLetterMirror
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedCopyLetterForm
public import SymPlGH.Evaluation.Odd.Record.LetterCentralAtoms

/-!
# The fused pair actions at a copy through the letter passage read on the parts through the positions of the points
(Lemma 15.17)

Lemma 15.17 (the positions of the points of `J` among the copies of the centre; the reading `∑_x R(h_x) ⊗ ρ_x`;
the diagonal read at the common reference:
`κ(j_i ⊗ x) = x p_i`).

Let the value of a copy `c` at the unit be its copy form `∑_j C_j (B_j ⊗ 1)`, and let every column act on one letter
as `∑_w R_(j w) ⊗ Π_w`: on `d` through `eSideRW` for the left action, on `dᵛ` through `passSideLW` for the right one.

* The whole right action on `[dᵛ, d]` reads the parts with `E x = ∑_j R_(j, pos x) B_j` when the `Π_w ⊗ 1` act on the
  parts `M_x` as the indicators of the positions `pos x`
  (`RecordDatum.RecordVacua.passRactW_copy_false_kronEigenReads_of_positions`).
* Beside a letter on the left (the left action on `[dᵛ, d]`, the right action on `[d, dᵛ]`) the products
  `R_(j w) B_j` pass that letter as `∑_t R'_(j w t) ⊗ Q_t`; when the `Q_t ⊗ Π_w` act on the parts as the indicators
  of positions `pos x = (t, w)`, the action reads the parts with `E x = ∑_j R'_(j, pos x)`
  (`RecordDatum.RecordVacua.fusedLactW_copy_false_kronEigenReads_of_positions`,
  `RecordDatum.RecordVacua.passRactW_copy_true_kronEigenReads_of_positions`).

A right multiplication by a central element passing a letter passes it as itself beside the identity of the letter,
`c⁻¹ (1 ⊗ R_z) c = R_z ⊗ 1` (`RecordDatum.rightCutMat_rightMul_of_letterCentral`): the one-term passed form.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The right multiplication through a passage read in `ℂ`.** -/
theorem rightCutMat_mapRing {Λ Y 𝕜 : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y] [CommRing 𝕜]
    (f : 𝕜 →+* ℂ) (P : RefPassage Λ Y 𝕜) (M : Matrix Λ Λ 𝕜) :
    rightCutMat (P.mapRing f) (M.map f) = (rightCutMat P M).map f := by
  have h1 : (1 : Matrix Y Y ℂ) ⊗ₖ M.map f = ((1 : Matrix Y Y 𝕜) ⊗ₖ M).map f := by
    ext p q
    simp only [kroneckerMap_apply, Matrix.map_apply, Matrix.one_apply, map_mul]
    split_ifs <;> simp
  rw [rightCutMat, rightCutMat, Matrix.map_mul, Matrix.map_mul, h1]
  rfl

namespace RecordVacua

variable (X : RecordVacua laws) {d : Fin R.letters} {hdd : R.dual (R.dual d) = d} {ξ : L.K}

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
