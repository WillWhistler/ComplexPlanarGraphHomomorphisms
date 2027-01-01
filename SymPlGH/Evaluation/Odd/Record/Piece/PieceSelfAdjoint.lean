module

public import SymPlGH.Evaluation.Odd.Record.WordCategory
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCuts

/-!
# A selected piece is self-adjoint (Section 15)

Lemma 15.17 (the pieces are the readers of the slots carried to the pair words, cut by the
atoms), Lemma 15.23.

For a self-adjoint opened reader `Θ` and a central self-adjoint `z`, the piece `φ† (z Θ) φ` carried along an opened
bimodule map `φ` is self-adjoint for the dagger of the opened words (`RecordDatum.adjoint_wordRd_piece`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **A selected piece is self-adjoint**: `(φ† (z Θ) φ)† = φ† (z Θ) φ` for `Θ = Θ†` and a central `z = z*`. -/
theorem adjoint_wordRd_piece {u v : List (Fin R.letters)} {φ : R.OMap u v} (hφ : R.OBimod laws φ)
    {z : R.Reg → L.K} (hz : R.IsCentral z) (hzs : R.star z = z) {Θ : R.OMap u u} (hΘ : R.OBimod laws Θ)
    (hΘa : oadj laws Θ = Θ) :
    (wordDagger laws).adjoint (wordRd laws (oadj laws φ) ≫ wordRd laws (ocut R z Θ) ≫ wordRd laws φ) =
      wordRd laws (oadj laws φ) ≫ wordRd laws (ocut R z Θ) ≫ wordRd laws φ := by
  have hc := obimod_ocut hz hΘ
  rw [(wordDagger laws).adjoint_comp, (wordDagger laws).adjoint_comp, ← wordRd_oadj laws hφ,
    ← wordRd_oadj laws hc, ← wordRd_oadj laws (obimod_oadj laws hφ), oadj_oadj laws φ hφ.1,
    oadj_ocut laws hz Θ hΘ.2.1, hzs, hΘa, Category.assoc]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
