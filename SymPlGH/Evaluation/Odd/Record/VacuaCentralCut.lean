module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellRule
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftCross

/-!
# A central projection of the empty word of the class passes every vacuum

Lemma 15.17 (the projection rule of Lemma 15.16, with `J` on the full unit, gives through the unitors the
equality of the two actions of `J(1_A)` on the neutral lift), Lemma 15.16 at the empty word.

The projection rule on the words of wire letters (`RecordVacua.ProjRuleOn`) applies at the empty word, a word of wire
letters. The cable of a vacuum through the empty word is its projection between the unitors, so the naturality of the
cable for the cut `z` of the identity of the empty word, a central idempotent, is the equality of the two actions of
`z` on the vacuum (`RecordVacua.ocut_e_eq_rcut_of_projRule`): `z` is an available cut of the vacua
(`RecordVacua.availableCuts_of_projRule`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces.Pair
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable {X : RecordVacua laws} (F : X.FusedLetters) {Act : ∀ {u : List (Fin R.letters)}, R.OMap u u → Prop}

/-- **A central idempotent whose cut of the empty word is of the class acts equally on both sides of every vacuum**
(Lemmas 15.16 and 15.17 at the empty word), when the projection rule holds on the words of wire letters for
the class: the cable through the empty word is the projection of the vacuum between the unitors. -/
theorem ocut_e_eq_rcut_of_projRule (hw : X.ProjRuleOn F.wire Act) {z : R.Reg → L.K} (hz : R.IsCentral z)
    (hzz : R.prod z z = z) (hA : Act (F.flatConj (ocut R z (oid laws [])))) (v : X.V) :
    ocut R z (X.e v) = rcut laws z (X.e v) := by
  have hJb : R.OBimod laws (ocut R z (oid laws [])) := obimod_ocut hz (obimod_oid laws [])
  have hJi : ocomp laws (ocut R z (oid laws [])) (ocut R z (oid laws [])) = ocut R z (oid laws []) := by
    rw [← ocut_ocomp, ocomp_oid_left laws _ hJb.1, ocut_ocut laws, hzz]
  have hnat := projRule_of_fused F hw v (ocut R z (oid laws [])) hA hJb 1 one_ne_zero
    (by rw [inv_one, one_smul]; exact hJi)
  have hJ : wordRd laws (ocut R z (oid laws [])) = wordCentral laws hz := by
    rw [wordRd_ocut laws hz (obimod_oid laws []), wordRd_oid, Category.comp_id]
    exact lact_unit (wordCentral laws hz)
  have he := congrArg (wordRd laws) hnat
  rw [wordRd_ocomp laws (obimod_otensor (obimod_oid laws _) hJb) (X.obimod_vcable v []),
    wordRd_ocomp laws (X.obimod_vcable v []) (obimod_otensor hJb (obimod_oid laws _)),
    wordRd_otensor laws (obimod_oid laws _) hJb, wordRd_otensor laws hJb (obimod_oid laws _), wordRd_oid, hJ,
    wordRd_vcable, wcable_nil, MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id] at he
  have h2 := congrArg (fun k => (ρ_ (⟨X.host v⟩ : WordCat laws)).inv ≫ k ≫ (λ_ (⟨X.host v⟩ : WordCat laws)).hom) he
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc] at h2
  have e1 : ract (wordCentral laws hz) (⟨X.host v⟩ : WordCat laws) ≫ wordRd laws (X.e v) =
      wordRd laws (X.e v) ≫ lact (wordCentral laws hz) (⟨X.host v⟩ : WordCat laws) := by
    simpa only [ract, lact, Category.assoc] using h2
  refine wordRd_injective laws (obimod_ocut hz (X.obimod_e v)) (obimod_rcut hz (X.obimod_e v)) ?_
  rw [wordRd_ocut laws hz (X.obimod_e v), wordRd_rcut hz (X.obimod_e v)]
  change lact (wordCentral laws hz) (⟨X.host v⟩ : WordCat laws) ≫ wordRd laws (X.e v) =
    wordRd laws (X.e v) ≫ ract (wordCentral laws hz) (⟨X.host v⟩ : WordCat laws)
  rw [lact_natural, ← ract_natural, e1]

/-- **A central idempotent whose cut of the empty word is of the class is an available cut of the
vacua** (Lemmas 15.16 and 15.17 at the empty word). -/
theorem availableCuts_of_projRule (hw : X.ProjRuleOn F.wire Act) {z : R.Reg → L.K} (hz : R.IsCentral z)
    (hzz : R.prod z z = z) (hA : Act (F.flatConj (ocut R z (oid laws [])))) : X.AvailableCuts (· = z) := by
  rintro v h rfl
  exact ocut_e_eq_rcut_of_projRule F hw hz hzz hA v

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
