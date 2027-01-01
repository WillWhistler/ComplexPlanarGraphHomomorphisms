module

public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedPlaces
public import SymPlGH.Even.Record.ResolvedReaders

/-!
# The opened projection of a place as the reader of an action at a slot (Lemmas 13.19 and 15.17)

Lemma 13.19 (opened points: the reader of a slot is `∑ R(h_(i,·)) ⊗ ρ`), Lemma 15.17 (the action of
the opened `J` on the pair).

At the place of a slot `i` of the sort `s`, the opened projection `Θ = ∑_h (z_h)ᴴ ⊗ ρ_h` of a natural dagger action
`ρ` is the reader of an action at the slot, `∑_h R(h_(i,h)) ⊗ ρ_hᴴ`, with `h_(i,h)` the image of the coordinate `h` of
the code at the slot (`FrameResolution.copyImage`): `Θ` is self-adjoint and the right multiplication by the image of a
coordinate is its slot reader. No commutativity of the code is used.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Coords.FrameResolution

open Matrix SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k) {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The opened projection of the place of a slot is the reader of the action at the slot**:
`Θ_(x_i) = ∑_h R(h_(i,h)) ⊗ ρ_hᴴ`. -/
theorem openedProj_eq_actionReader {s : σ} {ρ : Matrix Y ((F.code s).H × Y) ℂ} (hρ : (F.code s).PlaceAction ρ)
    (i : Fin (Fintype.card (C.X s))) :
    R.openedProj s ρ ((Fintype.equivFin (C.X s)).symm i) =
      SymPlGH.Even.Record.actionReader R.toSlotFrame.mul (R.copyImage s i) fun h => (placeSlice ρ h)ᴴ := by
  rw [← R.openedProj_conjTranspose hρ, openedProj, Matrix.conjTranspose_sum, SymPlGH.Even.Record.actionReader]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose, R.rightMulM_copyImage]

end SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Coords.FrameResolution
