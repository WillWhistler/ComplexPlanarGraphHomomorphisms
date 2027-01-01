module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeFusedTwist

/-!
# The whole turned left action of a twisted vacuum commutes with a twisted right leg (Lemmas 13.27 and 15.17)

Lemma 15.17 (the legs of `J` act on `S^v` by the right
action), Lemma 15.17 (the host acts on the first letter by its whole turned action), Lemma 13.27 (the
slot arrows act by conjugation with `α_g`).

A square of opened maps `A (1_h ⊗ f) = f (A ⊗ 1_x)` of a left action `A` of `h` on `d` and a right action `f` of `x`
on `d` is, read in the opened words, the commutation `α⁻¹ (A ▷ x) f = (h ◁ f) A` of the two actions
(`RecordDatum.leftRightComm_wordRd_of_osquare`). The square is kept by every slot twist
(`RecordDatum.leftRight_osquare_otwist`). So when the turned action on `d` and the projection of a vacuum are the
twists by `k` of maps `S₀`, `e₀`, and the untwisted action `S₀ (e₀ ⊗ 1)` makes a square with a right action `f₁`, the
whole turned left action commutes with the twist of `f₁` (`RecordDatum.RecordVacua.wholeTurnedR_leftRightComm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **A square of opened maps is a commutation of the actions they read** (Lemma 15.17): from
`A (1_h ⊗ f) = f (A ⊗ 1_x)` for bimodule maps `A : h d → d` and `f : d x → d`, the reading of `A` as a left action of
`h` on `d` commutes with the reading of `f` as a right action of `x` on `d`. -/
theorem leftRightComm_wordRd_of_osquare {h d x : List (Fin R.letters)} {A : R.OMap (h ++ d) d}
    {f : R.OMap (d ++ x) d} (hA : R.OBimod laws A) (hf : R.OBimod laws f)
    (hsq : ocomp laws A (otensor laws (oid laws h) f) =
      ocast R (List.append_assoc h d x) rfl (ocomp laws f (otensor laws A (oid laws x))))
    (A' : (⟨h⟩ : WordCat laws) ⊗ (⟨d⟩ : WordCat laws) ⟶ ⟨d⟩) (hA' : A' = wordRd laws A) :
    (α_ (⟨h⟩ : WordCat laws) ⟨d⟩ ⟨x⟩).inv ≫ (A' ▷ (⟨x⟩ : WordCat laws)) ≫ wordRd laws f =
      ((⟨h⟩ : WordCat laws) ◁ wordRd laws f) ≫ A' := by
  subst hA'
  have e := congrArg (wordRd laws) hsq
  rw [wordRd_ocomp laws (obimod_otensor (obimod_oid laws h) hf) hA, wordRd_otensor laws (obimod_oid laws h) hf,
    wordRd_oid, wordRd_ocast, wordRd_ocomp laws (obimod_otensor hA (obimod_oid laws x)) hf,
    wordRd_otensor laws hA (obimod_oid laws x), wordRd_oid] at e
  simp only [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id, eqToHom_refl, Category.comp_id] at e
  rw [e]
  rfl

/-- **A square of a left and a right action is kept by a slot twist** (Lemma 13.27). -/
theorem leftRight_osquare_otwist (k : R.Perms) {h d x : List (Fin R.letters)} {A : R.OMap (h ++ d) d}
    {f : R.OMap (d ++ x) d} (hA : R.LeftLinear A) (hf : R.LeftLinear f)
    (hsq : ocomp laws A (otensor laws (oid laws h) f) =
      ocast R (List.append_assoc h d x) rfl (ocomp laws f (otensor laws A (oid laws x)))) :
    ocomp laws (otwist laws k A) (otensor laws (oid laws h) (otwist laws k f)) =
      ocast R (List.append_assoc h d x) rfl
        (ocomp laws (otwist laws k f) (otensor laws (otwist laws k A) (oid laws x))) := by
  have e := congrArg (otwist laws k) hsq
  rwa [otwist_ocomp laws k hA, otwist_otensor, otwist_oid, otwist_ocast, otwist_ocomp laws k hf, otwist_otensor,
    otwist_oid] at e

namespace RecordVacua

variable {laws} {X : RecordVacua laws} {d : Fin R.letters} {B : X.BlockLetterActs d}

/-- **The whole turned left action of a twisted vacuum commutes with a twisted right leg** (Lemmas 13.27 and 15.17): if
the turned action on `d` and the projection of the vacuum at `v` are the twists by `k` of
`S₀` and `e₀`, and the untwisted action `S₀ (e₀ ⊗ 1)` makes a square with a right action `f₁` of `x` on `d`, then the
whole turned left action commutes with the reading of the twist of `f₁`. -/
theorem wholeTurnedR_leftRightComm (hB : B.Obimod) (ξ : L.K) (v : X.V)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) (k : R.Perms)
    {S₀ : R.OMap (X.host v ++ [d]) [d]} {e₀ : R.OMap (X.host v) (X.host v)} (hS₀ : R.LeftLinear S₀)
    (hS : X.turnedSideRU B v hH = otwist laws k S₀) (he : X.e v = otwist laws k e₀)
    {x : List (Fin R.letters)} {f₁ : R.OMap ([d] ++ x) [d]} (hf₁ : R.LeftLinear f₁)
    (hf : R.OBimod laws (otwist laws k f₁))
    (hsq : ocomp laws (ocomp laws S₀ (otensor laws e₀ (oid laws [d]))) (otensor laws (oid laws (X.host v)) f₁) =
      ocast R (List.append_assoc _ _ _) rfl
        (ocomp laws f₁ (otensor laws (ocomp laws S₀ (otensor laws e₀ (oid laws [d]))) (oid laws x)))) :
    (α_ (X.rH v) (⟨[d]⟩ : WordCat laws) ⟨x⟩).inv ≫ (X.wholeTurnedR B ξ v hH ▷ (⟨x⟩ : WordCat laws)) ≫
        wordRd laws (otwist laws k f₁) =
      (X.rH v ◁ wordRd laws (otwist laws k f₁)) ≫ X.wholeTurnedR B ξ v hH := by
  have hA₁ : R.LeftLinear (ocomp laws S₀ (otensor laws e₀ (oid laws [d]))) :=
    leftLinear_ocomp_of_left (laws := laws) hS₀ _
  have hT : otwist laws k (ocomp laws S₀ (otensor laws e₀ (oid laws [d]))) =
      ocomp laws (X.turnedSideRU B v hH) (otensor laws (X.e v) (oid laws [d])) := by
    rw [otwist_ocomp laws k hS₀, otwist_otensor, otwist_oid, ← hS, ← he]
  have hob : R.OBimod laws (ocomp laws (X.turnedSideRU B v hH) (otensor laws (X.e v) (oid laws [d]))) :=
    obimod_ocomp (obimod_turnedSideRU hB v hH) (obimod_otensor (X.obimod_e v) (obimod_oid laws _))
  have hsq' := leftRight_osquare_otwist laws k hA₁ hf₁ hsq
  rw [hT] at hsq'
  have hc := leftRightComm_wordRd_of_osquare laws hob hf hsq'
    (wordRd laws (ocomp laws (X.turnedSideRU B v hH) (otensor laws (X.e v) (oid laws [d])))) rfl
  have hw : X.wholeTurnedR B ξ v hH = L.complexEmbedding ξ •
      wordRd laws (ocomp laws (X.turnedSideRU B v hH) (otensor laws (X.e v) (oid laws [d]))) := by
    rw [wordRd_ocomp laws (obimod_otensor (X.obimod_e v) (obimod_oid laws _)) (obimod_turnedSideRU hB v hH),
      wordRd_otensor laws (X.obimod_e v) (obimod_oid laws _), wordRd_oid, MonoidalCategory.tensorHom_id]
  rw [hw, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, hc]

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
