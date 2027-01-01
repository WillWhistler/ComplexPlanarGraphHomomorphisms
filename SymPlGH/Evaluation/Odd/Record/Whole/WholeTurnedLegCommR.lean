module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeFusedTwist

/-!
# The whole turned right action of a twisted vacuum commutes with a twisted left leg (Lemmas 13.27 and 15.17)

Lemma 15.17 (the legs of `J` act on the letters by their
actions), Lemma 15.17 (the host acts on the second letter by its whole turned right action), Lemma 13.27 (the slot
arrows act by conjugation with `α_g`).

The mirror of the left law. A square of opened maps `A (g ⊗ 1_h) = g (1_y ⊗ A)` of a right action `A` of `h` on `e`
and a left action `g` of `y` on `e` is, read in the opened words, the commutation `α (y ◁ A) g = (g ▷ h) A` of the two
actions (`RecordDatum.rightLeftComm_wordRd_of_osquare`). The square is kept by every slot twist
(`RecordDatum.rightLeft_osquare_otwist`). So when the turned right action on `dᵛ` and the projection of a vacuum are
the twists by `k` of maps `S₀`, `e₀`, and the untwisted action `S₀ (1 ⊗ e₀)` makes a square with a left action `g₁`,
the whole turned right action commutes with the twist of `g₁` (`RecordDatum.RecordVacua.wholeTurnedL_rightLeftComm`).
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
`A (g ⊗ 1_h) = g (1_y ⊗ A)` for bimodule maps `A : e h → e` and `g : y e → e`, the reading of `A` as a right action
of `h` on `e` commutes with the reading of `g` as a left action of `y` on `e`. -/
theorem rightLeftComm_wordRd_of_osquare {h e y : List (Fin R.letters)} {A : R.OMap (e ++ h) e}
    {g : R.OMap (y ++ e) e} (hA : R.OBimod laws A) (hg : R.OBimod laws g)
    (hsq : ocomp laws A (otensor laws g (oid laws h)) =
      ocast R (List.append_assoc y e h).symm rfl (ocomp laws g (otensor laws (oid laws y) A)))
    (A' : (⟨e⟩ : WordCat laws) ⊗ (⟨h⟩ : WordCat laws) ⟶ ⟨e⟩) (hA' : A' = wordRd laws A) :
    (α_ (⟨y⟩ : WordCat laws) ⟨e⟩ ⟨h⟩).hom ≫ ((⟨y⟩ : WordCat laws) ◁ A') ≫ wordRd laws g =
      (wordRd laws g ▷ (⟨h⟩ : WordCat laws)) ≫ A' := by
  subst hA'
  have e := congrArg (wordRd laws) hsq
  rw [wordRd_ocomp laws (obimod_otensor hg (obimod_oid laws h)) hA, wordRd_otensor laws hg (obimod_oid laws h),
    wordRd_oid, wordRd_ocast, wordRd_ocomp laws (obimod_otensor (obimod_oid laws y) hA) hg,
    wordRd_otensor laws (obimod_oid laws y) hA, wordRd_oid] at e
  simp only [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id, eqToHom_refl, Category.comp_id] at e
  rw [e]
  rfl

/-- **A square of a right and a left action is kept by a slot twist** (Lemma 13.27). -/
theorem rightLeft_osquare_otwist (k : R.Perms) {h e y : List (Fin R.letters)} {A : R.OMap (e ++ h) e}
    {g : R.OMap (y ++ e) e} (hA : R.LeftLinear A) (hg : R.LeftLinear g)
    (hsq : ocomp laws A (otensor laws g (oid laws h)) =
      ocast R (List.append_assoc y e h).symm rfl (ocomp laws g (otensor laws (oid laws y) A))) :
    ocomp laws (otwist laws k A) (otensor laws (otwist laws k g) (oid laws h)) =
      ocast R (List.append_assoc y e h).symm rfl
        (ocomp laws (otwist laws k g) (otensor laws (oid laws y) (otwist laws k A))) := by
  have e := congrArg (otwist laws k) hsq
  rwa [otwist_ocomp laws k hA, otwist_otensor, otwist_oid, otwist_ocast, otwist_ocomp laws k hg, otwist_otensor,
    otwist_oid] at e

namespace RecordVacua

variable {laws} {X : RecordVacua laws} {d : Fin R.letters} {B : X.BlockLetterActs d}

/-- **The whole turned right action of a twisted vacuum commutes with a twisted left leg** (Lemmas 13.27 and 15.17): if
the turned right action on `dᵛ` and the projection of the vacuum at `v` are the twists by
`k` of `S₀` and `e₀`, and the untwisted action `S₀ (1 ⊗ e₀)` makes a square with a left action `g₁` of `y` on `dᵛ`,
then the whole turned right action commutes with the reading of the twist of `g₁`. -/
theorem wholeTurnedL_rightLeftComm (hB : B.Obimod) (ξ : L.K) (v : X.V)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d]) (k : R.Perms)
    {S₀ : R.OMap ([R.dual d] ++ X.host v) [R.dual d]} {e₀ : R.OMap (X.host v) (X.host v)}
    (hS₀ : R.LeftLinear S₀)
    (hS : X.turnedSideLU B v hH = otwist laws k S₀) (he : X.e v = otwist laws k e₀)
    {y : List (Fin R.letters)} {g₁ : R.OMap (y ++ [R.dual d]) [R.dual d]} (hg₁ : R.LeftLinear g₁)
    (hg : R.OBimod laws (otwist laws k g₁))
    (hsq : ocomp laws (ocomp laws S₀ (otensor laws (oid laws [R.dual d]) e₀)) (otensor laws g₁ (oid laws (X.host v))) =
      ocast R (List.append_assoc _ _ _).symm rfl
        (ocomp laws g₁ (otensor laws (oid laws y) (ocomp laws S₀ (otensor laws (oid laws [R.dual d]) e₀))))) :
    (α_ (⟨y⟩ : WordCat laws) ⟨[R.dual d]⟩ (X.rH v)).hom ≫
        ((⟨y⟩ : WordCat laws) ◁ X.wholeTurnedL B ξ v hH) ≫ wordRd laws (otwist laws k g₁) =
      (wordRd laws (otwist laws k g₁) ▷ X.rH v) ≫ X.wholeTurnedL B ξ v hH := by
  have hA₁ : R.LeftLinear (ocomp laws S₀ (otensor laws (oid laws [R.dual d]) e₀)) :=
    leftLinear_ocomp_of_left (laws := laws) hS₀ _
  have hT : otwist laws k (ocomp laws S₀ (otensor laws (oid laws [R.dual d]) e₀)) =
      ocomp laws (X.turnedSideLU B v hH) (otensor laws (oid laws [R.dual d]) (X.e v)) := by
    rw [otwist_ocomp laws k hS₀, otwist_otensor, otwist_oid, ← hS, ← he]
  have hob : R.OBimod laws (ocomp laws (X.turnedSideLU B v hH) (otensor laws (oid laws [R.dual d]) (X.e v))) :=
    obimod_ocomp (obimod_turnedSideLU hB v hH) (obimod_otensor (obimod_oid laws _) (X.obimod_e v))
  have hsq' := rightLeft_osquare_otwist laws k hA₁ hg₁ hsq
  rw [hT] at hsq'
  have hc := rightLeftComm_wordRd_of_osquare laws hob hg hsq'
    (wordRd laws (ocomp laws (X.turnedSideLU B v hH) (otensor laws (oid laws [R.dual d]) (X.e v)))) rfl
  have hw : X.wholeTurnedL B ξ v hH = L.complexEmbedding ξ •
      wordRd laws (ocomp laws (X.turnedSideLU B v hH) (otensor laws (oid laws [R.dual d]) (X.e v))) := by
    rw [wordRd_ocomp laws (obimod_otensor (obimod_oid laws _) (X.obimod_e v)) (obimod_turnedSideLU hB v hH),
      wordRd_otensor laws (obimod_oid laws _) (X.obimod_e v), wordRd_oid, MonoidalCategory.id_tensorHom]
  rw [hw, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.smul_comp, Linear.comp_smul, hc]

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
