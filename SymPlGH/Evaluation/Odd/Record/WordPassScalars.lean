module

public import SymPlGH.Evaluation.Odd.Record.LetterAtoms
public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellDensity
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftsOfVacua
public import SymPlGH.Evaluation.Odd.Record.SameTransportWeak
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCutsOn
public import SymPlGH.Evaluation.Odd.Record.TransportPasses
public import SymPlGH.Evaluation.Odd.Record.RecordFamily
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedMonoidal

/-!
# Central elements passing words: the letters read on them and the whole lifts (Lemmas 15.16 and 15.17)

Lemma 15.16 (the positions commute with the probes), Lemma 15.17 (the scalars passing the letters).

A central element passes a word when its two cuts agree on the identity of the word. Then its two cuts agree on every
bimodule map out of the word (`RecordDatum.ocut_eq_rcut_of_word`), passing is kept by concatenation
(`RecordDatum.cut_oid_append`), and it passes a letter read isometrically on the word
(`RecordDatum.cut_oid_of_isometry`). So a central element passing the words of wire letters of the letters of a set
passes those letters (`RecordDatum.RecordVacua.FusedLetters.letterCentralOn_of_fl`), and one passing the doubled host
words is a scalar of the whole lifts of realized vacua (`RecordDatum.RecordVacua.scalar_of_passHost`): it lies in the
algebra of scalars passing the letters of the set
(`RecordDatum.RecordVacua.FusedLetters.mem_scalarLetterAlgebra_of_fl`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **A central element passing a word passes every bimodule map out of the word.** -/
theorem ocut_eq_rcut_of_word {z : R.Reg → L.K} (hz : R.IsCentral z) {w v : List (Fin R.letters)}
    (hw : ocut R z (oid laws w) = rcut laws z (oid laws w)) (g : R.OMap w v) (hg : R.OBimod laws g) :
    ocut R z g = rcut laws z g := by
  rw [← ocomp_oid_right laws g, ← ocomp_ocut_right laws hz g (oid laws w) hg.1 hg.2.1, hw,
    ocomp_rcut hz g (oid laws w) hg.1 (obimod_oid laws w)]

/-- **Passing words is kept by concatenation.** -/
theorem cut_oid_append {z : R.Reg → L.K} (hz : R.IsCentral z) {u w : List (Fin R.letters)}
    (hu : ocut R z (oid laws u) = rcut laws z (oid laws u)) (hw : ocut R z (oid laws w) = rcut laws z (oid laws w)) :
    ocut R z (oid laws (u ++ w)) = rcut laws z (oid laws (u ++ w)) := by
  rw [← otensor_oid_oid laws u w, ← otensor_ocut_left laws hz, hu,
    otensor_rcut_left laws hz (oid laws u) (oid laws w) (leftLinear_oid laws w), hw, otensor_rcut_right]

/-- **A central element passing a word passes a word read isometrically on it.** -/
theorem cut_oid_of_isometry {z : R.Reg → L.K} (hz : R.IsCentral z) {u w : List (Fin R.letters)}
    {φ : R.OMap u w} (hφ : R.OBimod laws φ) (hφi : ocomp laws (oadj laws φ) φ = oid laws u)
    (hw : ocut R z (oid laws w) = rcut laws z (oid laws w)) :
    ocut R z (oid laws u) = rcut laws z (oid laws u) := by
  rw [← hφi, ocut_ocomp, ocut_eq_rcut_of_word hz hw (oadj laws φ) (obimod_oadj laws hφ),
    ← rcut_ocomp hz (oadj laws φ) φ hφ]

namespace RecordVacua

variable {X : RecordVacua laws}

/-- **A central element passing the words of wire letters of the letters of a set passes those letters.** -/
theorem FusedLetters.letterCentralOn_of_fl (F : X.FusedLetters) {ls : Set (Fin R.letters)} {z : R.Reg → L.K}
    (hz : R.IsCentral z) (hfl : ∀ c ∈ ls, ocut R z (oid laws (F.fl c)) = rcut laws z (oid laws (F.fl c))) :
    R.LetterCentralOn laws ls z :=
  ⟨hz, fun c hc => cut_oid_of_isometry hz (F.obimod_φ c) (F.φ_iso c) (hfl c hc)⟩

/-- **A central element passing the doubled host words is a scalar of the whole lifts of realized vacua.** -/
theorem scalar_of_passHost (hW : X.wholeLifts.Laws) {z : R.Reg → L.K} (hz : R.IsCentral z)
    (hH : ∀ v, ocut R z (oid laws (X.host v)) = rcut laws z (oid laws (X.host v))) : X.wholeLifts.Scalar z :=
  ⟨hz, fun t => ocut_eq_rcut_of_word hz (cut_oid_append hz (hH t.1) (hH t.1)) (X.wholeLifts.proj t)
    (hW.obimod_proj t)⟩

/-- **A central element passing the words of wire letters of the letters of a set and the host words lies in the
algebra of the scalars of the whole lifts passing the letters of the set.** -/
theorem FusedLetters.mem_scalarLetterAlgebra_of_fl (F : X.FusedLetters) (hW : X.wholeLifts.Laws)
    {ls : Set (Fin R.letters)} {z : R.Reg → L.K} (hz : R.IsCentral z)
    (hfl : ∀ c ∈ ls, ocut R z (oid laws (F.fl c)) = rcut laws z (oid laws (F.fl c)))
    (hH : ∀ v, ocut R z (oid laws (X.host v)) = rcut laws z (oid laws (X.host v))) :
    (X.wholeLifts.scalarLetterAlgebra hW ls).mem z :=
  ⟨F.letterCentralOn_of_fl hz hfl, scalar_of_passHost hW hz hH⟩

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
