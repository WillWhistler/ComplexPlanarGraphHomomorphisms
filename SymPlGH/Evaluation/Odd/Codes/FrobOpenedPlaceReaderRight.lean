module

public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedPlaceReader
public import SymPlGH.Evaluation.Odd.Codes.FrobOpenedPlacesRight

/-!
# The reader of an action at a slot is right linear (Lemmas 13.19 and 13.23)

Lemma 13.19 (opened points: the reader of a slot is `∑ R(h_(i,·)) ⊗ ρ`; the merges intertwine both
actions), Lemma 13.23.

For a natural dagger action `ρ` of any code `s` on the strand of a carrier `V`, natural slice by slice for the passage
of every code through the carrier and through the line of `s`, the reader of the action at a slot `i`,
`∑_h R(h_(i,h)) ⊗ ρ_hᴴ`, commutes with the right action of the regular frame through the inverse passage of the carrier
(`FrameResolution.actionReader_copyImage_right`): it is the opened projection of the place of the slot
(`openedProj_eq_actionReader`), which is right linear (`openedProj_natural`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Coords.FrameResolution

open Matrix SymPlGH.Evaluation.Odd.Structure SymPlGH.Even.Record
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k) {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The reader of a natural action at a slot is right linear** (Lemmas 13.23 and 13.19): `∑_h R(h_(i,h)) ⊗ ρ_hᴴ`
commutes with the right action of the regular frame through the inverse passage of the carrier. -/
theorem actionReader_copyImage_right {s : σ} {ρ : Matrix Y ((F.code s).H × Y) ℂ} (hρ : (F.code s).PlaceAction ρ)
    (V : F.Carrier Y) (nat : ∀ t, PassReaderNatural (V.pass t) (F.T t s) (placeSlice ρ))
    (i : Fin (Fintype.card (C.X s))) :
    actionReader R.toSlotFrame.mul (R.copyImage s i) (fun h => (placeSlice ρ h)ᴴ) *
        rightActThrough R.toSlotFrame.mul (R.carrierPass V)ᴴ =
      rightActThrough R.toSlotFrame.mul (R.carrierPass V)ᴴ *
        (actionReader R.toSlotFrame.mul (R.copyImage s i) (fun h => (placeSlice ρ h)ᴴ) ⊗ₖ
          (1 : Matrix (Fin k) (Fin k) ℂ)) := by
  rw [← R.openedProj_eq_actionReader hρ i]
  exact R.openedProj_natural hρ V nat _

end SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily.Coords.FrameResolution
