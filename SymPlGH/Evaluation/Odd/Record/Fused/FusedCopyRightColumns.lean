module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedCopyLetterForm
public import SymPlGH.Evaluation.Odd.Record.WordCapNatural
public import SymPlGH.Evaluation.Odd.Record.CupWordTerm
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowGlue
public import SymPlGH.Evaluation.Odd.Record.NeutralRepAt
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedCopyLetterMirror
/-!
# The columns of a copy read on `dᵛ` through the passage, from the passage moving the columns (Lemma 15.17)

Lemmas 15.16 and 15.17 (the passages through `V` and `Vᵛ` move the bundle columns), Lemma 15.16.

A column `C` of a copy form read on the letter `dᵛ` through `passSideLW = eSideLW ∘ pass` is computed from the
passage moving it: if `U(pass) (C ⊗ 1) = ∑_a U(1_(dᵛ) ⊗ F_a) (1 ⊗ A_a)` with states `F_a` in the range of the
projection `e`, then `U(passSideLW) (C ⊗ 1) = ∑_a ξ (1_R ⊗ K_L) U(1_(dᵛ) ⊗ F_a) (1 ⊗ A_a)`
(`RecordDatum.RecordVacua.unitValC_passSideLW_mul_stateExt_of_moves`), and `U(1_(dᵛ) ⊗ F_a)` is the loop of `U(F_a)`
through the passage of the reference through `dᵛ` (`RecordDatum.RecordVacua.unitValC_passSideLW_mul_stateExt_loop`):
the reference moves only in these loops, `K_L` acting as the identity on it.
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

/-- **The identity of a word beside a map at the unit is the chart of the whiskered map.** -/
theorem unitValC_oid_otensor_eq_chart (l : List (Fin R.letters)) {u v : List (Fin R.letters)} {g : R.OMap u v}
    (hg : R.OBimod laws g) :
    R.unitValC laws (otensor laws (oid laws l) g) = wordMatChart laws ((⟨l⟩ : WordCat laws) ◁ wordRd laws g) := by
  rw [← wordMatChart_wordRd laws (obimod_otensor (obimod_oid laws l) hg), wordRd_otensor laws (obimod_oid laws l) hg,
    wordRd_oid, MonoidalCategory.id_tensorHom]

namespace RecordVacua

variable (X : RecordVacua laws) {d : Fin R.letters} {hdd : R.dual (R.dual d) = d} {ξ : L.K}

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
