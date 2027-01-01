module

public import SymPlGH.Evaluation.Odd.Record.VacuumCutForms
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedHostNatural
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutOpened

@[expose] public section

attribute [local simp] Function.swap

/-!
# The laws of the passages of a host through a letter, as opened maps and on the opened words

Lemma 15.17 (the passages pass the product, the two factors in turn, and flip the unit),
Lemma 15.16 (the structural maps lift naturally for the passages through `W` and `Wᵛ`; the coefficients of a
structural code map on copies are central and pass the carriers).

The laws of a passage `p : h ++ [c] → [c] ++ h` of a host `(E, M, U)` of opened maps through a letter
(`OpenedPassLaws`) are equations of opened maps: supported on the projection, unitary on its range on both sides,
passing the product with the two factors in turn along the identifications of the juxtaposed words, and flipping the
unit. They are carried by the slot twists (`OpenedPassLaws.twist`). Read on the opened words they are the first five
laws of `VacPassLaws`; a passage passing the product and a state passes the multiplication by the state
(`pass_mulByState`), so a passage passing the centre copies passes the copy cuts. With the braid relation for the
crossings these give the laws of the passages through the letter (`RecordVacua.vacPassLaws_of_opened`), and the laws
at every letter are the letter laws of realized vacua (`RecordVacua.letterLaws_of_vacPass`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Structure (mulByState)

/-! ### A passage passing the product passes the multiplication by a state -/

section Generic

variable {C : Type*} [Category C] [MonoidalCategory C] {H K : C} {E : H ⟶ H} {M : H ⊗ H ⟶ H} {P : H ⊗ K ⟶ K ⊗ H}

/-- **The cut form of the passage of a product, without the cuts**: when the passage is fixed by the projection on its
input and the product is supported on the projection, the passage of the product cut by the projection is the passage
of the product. -/
theorem pass_mul_of_cut (hE : E ≫ E = E) (hM : (H ◁ E) ≫ M = M) (hPl : (E ▷ K) ≫ P = P)
    (hcut : (M ▷ K) ≫ P = (α_ H H K).hom ≫ (E ⊗ₘ P) ≫ (α_ H K H).inv ≫ (P ⊗ₘ E) ≫ (α_ K H H).hom ≫ (K ◁ M)) :
    (M ▷ K) ≫ P = (α_ H H K).hom ≫ (H ◁ P) ≫ (α_ H K H).inv ≫ (P ▷ H) ≫ (α_ K H H).hom ≫ (K ◁ M) := by
  have _ := hE
  rw [hcut]
  simp only [MonoidalCategory.tensorHom_def, Category.assoc]
  rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, hPl,
    associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp, hM]

/-- **A passage passing the product and a state passes the multiplication by the state** (Lemma 15.16: the
coefficients on copies pass the carriers). -/
theorem pass_mulByState {c : 𝟙_ C ⟶ H}
    (hmul : (M ▷ K) ≫ P = (α_ H H K).hom ≫ (H ◁ P) ≫ (α_ H K H).inv ≫ (P ▷ H) ≫ (α_ K H H).hom ≫ (K ◁ M))
    (hc : (c ▷ K) ≫ P = (λ_ K).hom ≫ (ρ_ K).inv ≫ (K ◁ c)) :
    (mulByState M c ▷ K) ≫ P = P ≫ (K ◁ mulByState M c) := by
  unfold mulByState
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [hmul]
  have e1 : (c ▷ H ▷ K) ≫ (α_ H H K).hom ≫ (H ◁ P) ≫ (α_ H K H).inv =
      (α_ (𝟙_ C) H K).hom ≫ ((𝟙_ C) ◁ P) ≫ (α_ (𝟙_ C) K H).inv ≫ (c ▷ K ▷ H) := by
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, associator_inv_naturality_left]
  rw [reassoc_of% e1, ← comp_whiskerRight_assoc, hc]
  simp only [comp_whiskerRight, Category.assoc]
  have e2 : ((K ◁ c) ▷ H) ≫ (α_ K H H).hom ≫ (K ◁ M) = (α_ K (𝟙_ C) H).hom ≫ (K ◁ (c ▷ H)) ≫ (K ◁ M) := by
    rw [associator_naturality_middle_assoc]
  rw [e2]
  monoidal

end Generic

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {h : List (Fin R.letters)}

variable (E : R.OMap h h) (M : R.OMap (h ++ h) h) (U : R.OMap [] h) {c : Fin R.letters} in
/-- **The laws of a passage of a host of opened maps through a letter** (Lemma 15.16): a bimodule map,
supported on the projection on both sides, unitary on its range on both sides, passing the product with the two
factors in turn along the identifications of the juxtaposed words, and flipping the unit. -/
structure OpenedPassLaws (p : R.OMap (h ++ [c]) ([c] ++ h)) : Prop where
  obimod : R.OBimod laws p
  supp : ocomp laws (otensor laws (oid laws [c]) E) (ocomp laws p (otensor laws E (oid laws [c]))) = p
  unitary : ocomp laws (oadj laws p) p = otensor laws E (oid laws [c])
  unitary' : ocomp laws p (oadj laws p) = otensor laws (oid laws [c]) E
  mul : ocomp laws p (otensor laws M (oid laws [c])) =
    ocast R (List.append_assoc h h [c]).symm rfl
      (ocomp laws
        (ocast R (List.append_assoc h [c] h) rfl
          (ocomp laws (ocast R (List.append_assoc [c] h h).symm rfl (otensor laws (oid laws [c]) M))
            (otensor laws p E)))
        (otensor laws E p))
  unit : ocomp laws p (otensor laws U (oid laws [c])) = otensor laws (oid laws [c]) U

namespace OpenedPassLaws

variable {laws} {E : R.OMap h h} {M : R.OMap (h ++ h) h} {U : R.OMap [] h} {c : Fin R.letters}
  {p : R.OMap (h ++ [c]) ([c] ++ h)}

/-- **The slot twists carry the laws of a passage** (Lemma 13.27). -/
theorem twist (hp : OpenedPassLaws laws E M U p) (g : R.Perms) :
    OpenedPassLaws laws (otwist laws g E) (otwist laws g M) (otwist laws g U) (otwist laws g p) where
  obimod := obimod_otwist laws g hp.obimod
  supp := by
    have e := congrArg (otwist laws g) hp.supp
    simp only [otwist_ocomp laws g, otwist_otensor, otwist_oid, leftLinear_otensor, hp.obimod.1] at e
    exact e
  unitary := by
    have e := congrArg (otwist laws g) hp.unitary
    simp only [otwist_ocomp laws g, otwist_otensor, otwist_oid, otwist_oadj, leftLinear_oadj] at e
    exact e
  unitary' := by
    have e := congrArg (otwist laws g) hp.unitary'
    simp only [otwist_ocomp laws g, otwist_otensor, otwist_oid, otwist_oadj, hp.obimod.1] at e
    exact e
  mul := by
    have e := congrArg (otwist laws g) hp.mul
    rw [otwist_ocomp laws g hp.obimod.1, otwist_ocast, otwist_ocomp laws g (leftLinear_ocast _ _
        (leftLinear_ocomp_of_left laws (leftLinear_ocast _ _ (leftLinear_otensor laws _ _)) _)), otwist_ocast,
      otwist_ocomp laws g (leftLinear_ocast _ _ (leftLinear_otensor laws _ _)), otwist_ocast] at e
    simp only [otwist_otensor, otwist_oid] at e
    exact e
  unit := by
    have e := congrArg (otwist laws g) hp.unit
    simp only [otwist_ocomp laws g, otwist_otensor, otwist_oid, hp.obimod.1] at e
    exact e

variable (hp : OpenedPassLaws laws E M U p) (hE : R.OBimod laws E)
include hp hE

/-- The reading of the passage is supported on the projection. -/
theorem rd_supp : (wordRd laws E ▷ (⟨[c]⟩ : WordCat laws)) ≫ wordRd laws p ≫
    ((⟨[c]⟩ : WordCat laws) ◁ wordRd laws E) = wordRd laws p := by
  have e := congrArg (wordRd laws) hp.supp
  rw [wordRd_ocomp laws (obimod_ocomp hp.obimod (obimod_otensor hE (obimod_oid laws _)))
      (obimod_otensor (obimod_oid laws _) hE), wordRd_ocomp laws (obimod_otensor hE (obimod_oid laws _)) hp.obimod,
    wordRd_otensor laws hE (obimod_oid laws _), wordRd_otensor laws (obimod_oid laws _) hE, wordRd_oid,
    MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom, Category.assoc] at e
  exact e

/-- The reading of the passage is unitary on the range of the projection on its input. -/
theorem rd_unitary : wordRd laws p ≫ (wordDagger laws).adjoint (wordRd laws p) =
    wordRd laws E ▷ (⟨[c]⟩ : WordCat laws) := by
  have e := congrArg (wordRd laws) hp.unitary
  rw [wordRd_ocomp laws hp.obimod (obimod_oadj laws hp.obimod), wordRd_oadj laws hp.obimod,
    wordRd_otensor laws hE (obimod_oid laws _), wordRd_oid, MonoidalCategory.tensorHom_id] at e
  exact e

/-- The reading of the passage is unitary on the range of the projection on its output. -/
theorem rd_unitary' : (wordDagger laws).adjoint (wordRd laws p) ≫ wordRd laws p =
    (⟨[c]⟩ : WordCat laws) ◁ wordRd laws E := by
  have e := congrArg (wordRd laws) hp.unitary'
  rw [wordRd_ocomp laws (obimod_oadj laws hp.obimod) hp.obimod, wordRd_oadj laws hp.obimod,
    wordRd_otensor laws (obimod_oid laws _) hE, wordRd_oid, MonoidalCategory.id_tensorHom] at e
  exact e

/-- The reading of the passage flips the unit. -/
theorem rd_unit (hU : R.OBimod laws U) : (wordRd laws U ▷ (⟨[c]⟩ : WordCat laws)) ≫ wordRd laws p =
    (λ_ (⟨[c]⟩ : WordCat laws)).hom ≫ (ρ_ (⟨[c]⟩ : WordCat laws)).inv ≫ ((⟨[c]⟩ : WordCat laws) ◁ wordRd laws U) := by
  have e := congrArg (wordRd laws) hp.unit
  rw [wordRd_ocomp laws (obimod_otensor hU (obimod_oid laws _)) hp.obimod,
    wordRd_otensor laws hU (obimod_oid laws _), wordRd_otensor laws (obimod_oid laws _) hU, wordRd_oid,
    MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom] at e
  have hl : (λ_ (⟨[c]⟩ : WordCat laws)).hom = 𝟙 _ := rfl
  have hr : (ρ_ (⟨[c]⟩ : WordCat laws)).inv = 𝟙 _ := rfl
  rw [e, hl, hr, Category.id_comp, Category.id_comp]

/-- The reading of the passage passes the product, the two factors in turn. -/
theorem rd_mul (hM : R.OBimod laws M) (hEE : ocomp laws E E = E)
    (hME : ocomp laws M (otensor laws E E) = M) :
    (wordRd laws M ▷ (⟨[c]⟩ : WordCat laws)) ≫ wordRd laws p =
      (α_ (⟨h⟩ : WordCat laws) ⟨h⟩ ⟨[c]⟩).hom ≫ ((⟨h⟩ : WordCat laws) ◁ wordRd laws p) ≫
        (α_ (⟨h⟩ : WordCat laws) ⟨[c]⟩ ⟨h⟩).inv ≫ (wordRd laws p ▷ (⟨h⟩ : WordCat laws)) ≫
          (α_ (⟨[c]⟩ : WordCat laws) ⟨h⟩ ⟨h⟩).hom ≫ ((⟨[c]⟩ : WordCat laws) ◁ wordRd laws M) := by
  have hEi := wordRd_idem_of_omap laws hE hEE
  have hMs : ((⟨h⟩ : WordCat laws) ◁ wordRd laws E) ≫ wordRd laws M = wordRd laws M := by
    have e := wordRd_tensor_mul_of_omap laws hE hM hME
    rw [tensorHom_def', Category.assoc] at e
    rw [← e, ← MonoidalCategory.whiskerLeft_comp_assoc, hEi, e]
  have hPl : (wordRd laws E ▷ (⟨[c]⟩ : WordCat laws)) ≫ wordRd laws p = wordRd laws p := by
    conv_lhs => rw [← hp.rd_supp hE]
    rw [← comp_whiskerRight_assoc, hEi, hp.rd_supp hE]
  refine pass_mul_of_cut hEi hMs hPl ?_
  have e := congrArg (wordRd laws) hp.mul
  have hT1 := obimod_otensor hE hp.obimod
  have hT2 := obimod_otensor hp.obimod hE
  have hT3 := obimod_otensor (obimod_oid laws [c]) hM
  rw [wordRd_ocomp laws (obimod_otensor hM (obimod_oid laws _)) hp.obimod, wordRd_otensor laws hM (obimod_oid laws _),
    wordRd_oid, MonoidalCategory.tensorHom_id, wordRd_ocast,
    wordRd_ocomp laws hT1 (obimod_ocast _ _ (obimod_ocomp (obimod_ocast _ _ hT3) hT2)), wordRd_ocast,
    wordRd_ocomp laws hT2 (obimod_ocast _ _ hT3), wordRd_ocast, wordRd_otensor laws hE hp.obimod,
    wordRd_otensor laws hp.obimod hE, wordRd_otensor laws (obimod_oid laws [c]) hM, wordRd_oid,
    MonoidalCategory.id_tensorHom] at e
  rw [e]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have a1 : (α_ (⟨h⟩ : WordCat laws) ⟨h⟩ ⟨[c]⟩).hom =
      eqToHom (congrArg (WordCat.mk (laws := laws)) (List.append_assoc h h [c])) := rfl
  have a2 : (α_ (⟨h⟩ : WordCat laws) ⟨[c]⟩ ⟨h⟩).inv =
      eqToHom (congrArg (WordCat.mk (laws := laws)) (List.append_assoc h [c] h).symm) := rfl
  have a3 : (α_ (⟨[c]⟩ : WordCat laws) ⟨h⟩ ⟨h⟩).hom = 𝟙 _ := rfl
  rw [a1, a2, a3, Category.id_comp]

end OpenedPassLaws

namespace RecordVacua

variable {laws} (X : RecordVacua laws)

/-- **The letter laws of realized vacua from the laws of their passages through each letter.** -/
theorem letterLaws_of_vacPass
    (h : ∀ c, VacPassLaws (wordDagger laws) X.rH X.rE X.rM X.rU X.rX X.rQ ⟨[c]⟩ fun v => X.rP v c) :
    X.LetterLaws where
  pass_supp c := (h c).supp
  pass_unitary c := (h c).unitary
  pass_unitary' c := (h c).unitary'
  pass_mul c := (h c).mul
  pass_unit c := (h c).unit
  pass_braid c := (h c).braid
  pass_cut c := (h c).cut

/-- **The laws of the passages of realized vacua through a letter** (Lemma 15.16) from the laws of the passages as
opened maps at each vacuum, the braid relation for the crossings, and the passages of the states of the block cuts:
each block cut is the multiplication by a state passed by the passage as the unit is. -/
theorem vacPassLaws_of_opened {c : Fin R.letters}
    (hp : ∀ v, OpenedPassLaws laws (X.e v) (X.mul v) (X.unit v) (X.pass v c))
    (hEE : ∀ v, ocomp laws (X.e v) (X.e v) = X.e v)
    (hME : ∀ v, ocomp laws (X.mul v) (otensor laws (X.e v) (X.e v)) = X.mul v)
    (braid : ∀ v w, (X.rX v w ▷ (⟨[c]⟩ : WordCat laws)) ≫
      ((α_ (X.rH w) (X.rH v) (⟨[c]⟩ : WordCat laws)).hom ≫ (X.rH w ◁ X.rP v c) ≫
        (α_ (X.rH w) (⟨[c]⟩ : WordCat laws) (X.rH v)).inv ≫ (X.rP w c ▷ X.rH v) ≫
          (α_ (⟨[c]⟩ : WordCat laws) (X.rH w) (X.rH v)).hom) =
      ((α_ (X.rH v) (X.rH w) (⟨[c]⟩ : WordCat laws)).hom ≫ (X.rH v ◁ X.rP w c) ≫
        (α_ (X.rH v) (⟨[c]⟩ : WordCat laws) (X.rH w)).inv ≫ (X.rP v c ▷ X.rH w) ≫
          (α_ (⟨[c]⟩ : WordCat laws) (X.rH v) (X.rH w)).hom) ≫ ((⟨[c]⟩ : WordCat laws) ◁ X.rX v w))
    (st : ∀ v, X.ι v → R.OMap [] (X.host v)) (hst : ∀ v i, R.OBimod laws (st v i))
    (hQ : ∀ v i, X.Q v i = copyCutO laws (X.mul v) (st v i))
    (hstp : ∀ v i, ocomp laws (X.pass v c) (otensor laws (st v i) (oid laws [c])) =
      otensor laws (oid laws [c]) (st v i)) :
    VacPassLaws (wordDagger laws) X.rH X.rE X.rM X.rU X.rX X.rQ ⟨[c]⟩ fun v => X.rP v c where
  supp v := (hp v).rd_supp (X.obimod_e v)
  unitary v := (hp v).rd_unitary (X.obimod_e v)
  unitary' v := (hp v).rd_unitary' (X.obimod_e v)
  mul v := (hp v).rd_mul (X.obimod_e v) (X.obimod_mul v) (hEE v) (hME v)
  unit v := (hp v).rd_unit (X.obimod_e v) (X.obimod_unit v)
  braid := braid
  cut v i := by
    have hs : OpenedPassLaws laws (X.e v) (X.mul v) (st v i) (X.pass v c) :=
      { hp v with unit := hstp v i }
    show (wordRd laws (X.Q v i) ▷ _) ≫ _ = _ ≫ (_ ◁ wordRd laws (X.Q v i))
    rw [hQ v i, wordRd_copyCutO (X.obimod_mul v) (hst v i)]
    exact pass_mulByState ((hp v).rd_mul (X.obimod_e v) (X.obimod_mul v) (hEE v) (hME v))
      (hs.rd_unit (X.obimod_e v) (hst v i))

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
