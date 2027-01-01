module

public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedTRAtom
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeExteriorFusedReadings

@[expose] public section

attribute [local simp] Function.swap

/-!
# The turned block actions on a piece of side `true` at an atom, read on the pair word of its side (Lemma 15.17)

Lemmas 15.16 and 15.17.

A piece whose letter is read on `[d, dᵛ]` is on the side `true`, and its reading on the pair word of its side is the
reading of its letter recast to `[d, dᵛ]`. So a statement about the turned actions on the pair word of side `true`
transfers to the pair word of the side of the piece
(`RecordDatum.RecordVacua.FusedLetters.wordMatChart_pieceφ_of_fl`). With the atom readings of the left and right
turned actions this gives the block actions on the piece at an atom as scalars
(`RecordDatum.RecordVacua.FusedLetters.wordMatChart_pieceφ_turnedL_atom`,
`RecordDatum.RecordVacua.FusedLetters.wordMatChart_pieceφ_turnedR_atom`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable {X : RecordVacua laws}

namespace FusedLetters

variable (F : X.FusedLetters) {p : ℕ} {base : Fin p → Fin R.letters} {d : Fin R.letters}

private theorem wordMatChart_ocast_side (a : Fin p) (h : F.fl (base a) = [d, R.dual d]) {z : R.Reg → L.K}
    (Θ : R.OMap [base a] [base a])
    (T : ∀ b : Bool, (⟨[fusedX R d b, fusedY R d b]⟩ : WordCat laws) ⟶ ⟨[fusedX R d b, fusedY R d b]⟩) (s : ℂ)
    (b : Bool) (hb : b = true) (hb' : F.fl (base a) = [fusedX R d b, fusedY R d b])
    (H : wordMatChart laws ((wordRd laws (oadj laws (ocast R rfl h (F.φ (base a)))) ≫ wordRd laws (ocut R z Θ) ≫
        wordRd laws (ocast R rfl h (F.φ (base a)))) ≫ T true) =
      s • wordMatChart laws (wordRd laws (oadj laws (ocast R rfl h (F.φ (base a)))) ≫ wordRd laws (ocut R z Θ) ≫
        wordRd laws (ocast R rfl h (F.φ (base a))))) :
    wordMatChart laws ((wordRd laws (oadj laws (ocast R rfl hb' (F.φ (base a)))) ≫ wordRd laws (ocut R z Θ) ≫
        wordRd laws (ocast R rfl hb' (F.φ (base a)))) ≫ T b) =
      s • wordMatChart laws (wordRd laws (oadj laws (ocast R rfl hb' (F.φ (base a)))) ≫ wordRd laws (ocut R z Θ) ≫
        wordRd laws (ocast R rfl hb' (F.φ (base a)))) := by
  subst hb
  exact H

/-- **A scalar reading of a turned action on the pair word of side `true` is the reading on the pair word of the
side of a piece read on `[d, dᵛ]`.** -/
theorem wordMatChart_pieceφ_of_fl (hfl : ∀ a, F.fl (base a) = [R.dual d, d] ∨ F.fl (base a) = [d, R.dual d])
    (a : Fin p) (h : F.fl (base a) = [d, R.dual d]) {z : R.Reg → L.K} (Θ : R.OMap [base a] [base a])
    (T : ∀ b : Bool, (⟨[fusedX R d b, fusedY R d b]⟩ : WordCat laws) ⟶ ⟨[fusedX R d b, fusedY R d b]⟩) (s : ℂ)
    (H : wordMatChart laws ((wordRd laws (oadj laws (ocast R rfl h (F.φ (base a)))) ≫ wordRd laws (ocut R z Θ) ≫
        wordRd laws (ocast R rfl h (F.φ (base a)))) ≫ T true) =
      s • wordMatChart laws (wordRd laws (oadj laws (ocast R rfl h (F.φ (base a)))) ≫ wordRd laws (ocut R z Θ) ≫
        wordRd laws (ocast R rfl h (F.φ (base a))))) :
    wordMatChart laws ((wordRd laws (oadj laws (F.pieceφ d hfl a)) ≫ wordRd laws (ocut R z Θ) ≫
        wordRd laws (F.pieceφ d hfl a)) ≫ T (F.side d (base := base) a)) =
      s • wordMatChart laws (wordRd laws (oadj laws (F.pieceφ d hfl a)) ≫ wordRd laws (ocut R z Θ) ≫
        wordRd laws (F.pieceφ d hfl a)) := by
  have hs : F.side d (base := base) a = true := by
    unfold side
    simp only [h, decide_true]
  exact F.wordMatChart_ocast_side a h Θ T s _ hs (fl_side hfl a) H

variable {B : X.BlockLetterActs d}

end FusedLetters

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
