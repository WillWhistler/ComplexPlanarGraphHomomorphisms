module

public import SymPlGH.Evaluation.Odd.Record.Fused.FusedMirrorPerm
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutLaws
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotTwistCorners
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotOrbitSum
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedPairCups
public import SymPlGH.Evaluation.Odd.Record.ChartSlot

@[expose] public section

attribute [local simp] Function.swap

/-!
# The adjoint of the mate of a reading is the reading of an opened map, fixed by the slot twists
(Section 15)

Lemma 15.17 (the slot covariance).

A pairing of opened words whose cup and cap are readings of opened bimodule maps (`RecordDatum.OPairing`) bends an
opened map `f` to an opened map (`RecordDatum.OPairing.obend`) whose reading is the mate of the reading of `f`
(`RecordDatum.OPairing.wordRd_obend`); so the adjoint of the mate of the reading is the reading of the adjoint of the
bend (`RecordDatum.OPairing.mateAdjoint_wordRd`). When the slot twist fixes the cup and the cap, it commutes with the
bend (`RecordDatum.OPairing.otwist_obend`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Structure (mateAdjoint)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **A pairing of opened words read from opened maps**: an exact pairing of `u` with `u'` whose cup and cap are the
readings of opened bimodule maps. -/
structure OPairing (u u' : List (Fin R.letters)) where
  /-- The pairing. -/
  P : ExactPairing (⟨u⟩ : WordCat laws) ⟨u'⟩
  /-- The opened cup. -/
  cup : R.OMap [] (u ++ u')
  /-- The opened cap. -/
  cap : R.OMap (u' ++ u) []
  obimod_cup : R.OBimod laws cup
  obimod_cap : R.OBimod laws cap
  hcup : P.coevaluation' = wordRd laws cup
  hcap : P.evaluation' = wordRd laws cap

namespace OPairing

variable {laws} {u u' v v' : List (Fin R.letters)}

/-- **The bend of an opened map** `f : u → v` through the cup of `u` and the cap of `v`: a map `v' → u'`. -/
def obend (Pu : OPairing laws u u') (Pv : OPairing laws v v') (f : R.OMap u v) : R.OMap v' u' :=
  ocomp laws (ocast R (List.append_assoc _ _ _) (List.nil_append _) (otensor laws Pv.cap (oid laws u')))
    (ocomp laws (otensor laws (oid laws v') (otensor laws f (oid laws u')))
      (ocast R (List.append_nil _) rfl (otensor laws (oid laws v') Pu.cup)))

/-- The bend of a bimodule map through two pairings is a bimodule map. -/
theorem obimod_obend (Pu : OPairing laws u u') (Pv : OPairing laws v v') {f : R.OMap u v} (hf : R.OBimod laws f) :
    R.OBimod laws (obend Pu Pv f) :=
  obimod_ocomp (obimod_ocast _ _ (obimod_otensor Pv.obimod_cap (obimod_oid laws _)))
    (obimod_ocomp (obimod_otensor (obimod_oid laws _) (obimod_otensor hf (obimod_oid laws _)))
      (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) Pu.obimod_cup)))

/-- **The reading of the bend is the mate of the reading.** -/
theorem wordRd_obend (Pu : OPairing laws u u') (Pv : OPairing laws v v') {f : R.OMap u v} (hf : R.OBimod laws f) :
    wordRd laws (obend Pu Pv f) =
      @rightAdjointMate (WordCat laws) _ _ ⟨u⟩ ⟨v⟩ (@HasRightDual.mk (WordCat laws) _ _ ⟨u⟩ ⟨u'⟩ Pu.P)
        (@HasRightDual.mk (WordCat laws) _ _ ⟨v⟩ ⟨v'⟩ Pv.P) (wordRd laws f) := by
  unfold obend
  rw [wordRd_ocomp laws (obimod_ocomp (obimod_otensor (obimod_oid laws _) (obimod_otensor hf (obimod_oid laws _)))
      (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) Pu.obimod_cup)))
      (obimod_ocast _ _ (obimod_otensor Pv.obimod_cap (obimod_oid laws _))),
    wordRd_ocomp laws (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) Pu.obimod_cup))
      (obimod_otensor (obimod_oid laws _) (obimod_otensor hf (obimod_oid laws _))),
    wordRd_ocast, wordRd_ocast, wordRd_otensor laws (obimod_oid laws _) Pu.obimod_cup,
    wordRd_otensor laws (obimod_oid laws _) (obimod_otensor hf (obimod_oid laws _)),
    wordRd_otensor laws hf (obimod_oid laws _), wordRd_otensor laws Pv.obimod_cap (obimod_oid laws _),
    ← Pu.hcup, ← Pv.hcap]
  simp only [wordRd_oid, eqToHom_refl, Category.comp_id, MonoidalCategory.id_tensorHom,
    MonoidalCategory.tensorHom_id]
  unfold rightAdjointMate
  simp only [word_assoc_inv, word_leftUnitor_hom, word_rightUnitor_inv, eqToHom_refl, Category.assoc]
  erw [Category.comp_id]
  rfl

/-- **The adjoint of the mate of a reading is the reading of the adjoint of the bend.** -/
theorem mateAdjoint_wordRd (Pu : OPairing laws u u') (Pv : OPairing laws v v') {f : R.OMap u v}
    (hf : R.OBimod laws f) :
    mateAdjoint (wordDagger laws) Pu.P Pv.P (wordRd laws f) = wordRd laws (oadj laws (obend Pu Pv f)) := by
  unfold mateAdjoint
  rw [← wordRd_obend Pu Pv hf, wordRd_oadj laws (obimod_obend Pu Pv hf)]

/-- **The slot twist commutes with the bend** when it fixes the cup and the cap. -/
theorem otwist_obend (Pu : OPairing laws u u') (Pv : OPairing laws v v') (g : R.Perms)
    (hu : otwist laws g Pu.cup = Pu.cup) (hv : otwist laws g Pv.cap = Pv.cap) (f : R.OMap u v) :
    otwist laws g (obend Pu Pv f) = obend Pu Pv (otwist laws g f) := by
  unfold obend
  rw [otwist_ocomp laws g (leftLinear_ocast _ _ (leftLinear_otensor laws _ _)),
    otwist_ocomp laws g (leftLinear_otensor laws _ _), otwist_ocast, otwist_otensor, otwist_oid, hv,
    otwist_otensor, otwist_otensor, otwist_oid, otwist_oid, otwist_ocast, otwist_otensor, otwist_oid, hu]

/-! ### Pairings of letters, tensor products and transports -/

variable (laws) in
/-- **The pairing of a letter with its dual by its cup and its cap.** -/
def ofLetter (snake : R.Snake) (b : Fin R.letters) : OPairing laws [b] [R.dual b] where
  P := letterSnakePairing laws snake b
  cup := ocup laws b
  cap := ocap laws b
  obimod_cup := obimod_ocup laws b
  obimod_cap := obimod_ocap laws b
  hcup := rfl
  hcap := rfl

/-- **The pairing transported along equalities of the words.** -/
def congr (P : OPairing laws u u') {u₂ u₂' : List (Fin R.letters)} (h : u₂ = u) (h' : u₂' = u') :
    OPairing laws u₂ u₂' where
  P := @exactPairingCongr (WordCat laws) _ _ ⟨u₂⟩ ⟨u⟩ ⟨u₂'⟩ ⟨u'⟩ P.P (eqToIso (congrArg WordCat.mk h))
    (eqToIso (congrArg WordCat.mk h'))
  cup := ocast R rfl (by rw [h, h']) P.cup
  cap := ocast R (by rw [h, h']) rfl P.cap
  obimod_cup := obimod_ocast _ _ P.obimod_cup
  obimod_cap := obimod_ocast _ _ P.obimod_cap
  hcup := by
    subst h h'
    rw [exactPairingCongr_eqToIso_self, P.hcup]
    rfl
  hcap := by
    subst h h'
    rw [exactPairingCongr_eqToIso_self, P.hcap]
    rfl

/-- **The tensor product of two pairings of opened words**, nested. -/
def tensor {w w' : List (Fin R.letters)} (Pu : OPairing laws u u') (Pw : OPairing laws w w') :
    OPairing laws (u ++ w) (w' ++ u') where
  P := @ExactPairing.tensor (WordCat laws) _ _ ⟨u⟩ ⟨w⟩ ⟨u'⟩ ⟨w'⟩ Pu.P Pw.P
  cup := ocast R rfl (by simp) (ocomp laws (otensor laws (otensor laws (oid laws u) Pw.cup) (oid laws u'))
    (ocast R rfl (by simp) Pu.cup : R.OMap [] ((u ++ []) ++ u')))
  cap := ocomp laws Pw.cap (ocast R (by simp) (by simp)
    (otensor laws (oid laws w') (otensor laws Pu.cap (oid laws w))) : R.OMap ((w' ++ u') ++ (u ++ w)) (w' ++ w))
  obimod_cup := obimod_ocast _ _ (obimod_ocomp (obimod_otensor (obimod_otensor (obimod_oid laws _) Pw.obimod_cup)
    (obimod_oid laws _)) (obimod_ocast _ _ Pu.obimod_cup))
  obimod_cap := obimod_ocomp Pw.obimod_cap (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _)
    (obimod_otensor Pu.obimod_cap (obimod_oid laws _))))
  hcup := by
    rw [tensor_coevaluation_eq, Pu.hcup, Pw.hcup, wordRd_ocast,
      wordRd_ocomp laws (obimod_ocast _ _ Pu.obimod_cup) (obimod_otensor (obimod_otensor (obimod_oid laws _)
        Pw.obimod_cup) (obimod_oid laws _)), wordRd_ocast,
      wordRd_otensor laws (obimod_otensor (obimod_oid laws _) Pw.obimod_cup) (obimod_oid laws _),
      wordRd_otensor laws (obimod_oid laws _) Pw.obimod_cup]
    simp only [wordRd_oid, eqToHom_refl, Category.id_comp, MonoidalCategory.id_tensorHom,
      MonoidalCategory.tensorHom_id, word_assoc_hom, word_assoc_inv, word_rightUnitor_inv, Category.assoc,
      MonoidalCategory.eqToHom_whiskerRight, MonoidalCategory.whiskerLeft_eqToHom, eqToHom_trans]
  hcap := by
    rw [show (@ExactPairing.tensor (WordCat laws) _ _ ⟨u⟩ ⟨w⟩ ⟨u'⟩ ⟨w'⟩ Pu.P Pw.P).evaluation' = _ from
      @ExactPairing.tensor_evaluation (WordCat laws) _ _ ⟨u⟩ ⟨w⟩ ⟨u'⟩ ⟨w'⟩ Pu.P Pw.P]
    rw [show (@ExactPairing.evaluation (WordCat laws) _ _ ⟨u⟩ ⟨u'⟩ Pu.P) = wordRd laws Pu.cap from Pu.hcap,
      show (@ExactPairing.evaluation (WordCat laws) _ _ ⟨w⟩ ⟨w'⟩ Pw.P) = wordRd laws Pw.cap from Pw.hcap,
      wordRd_ocomp laws (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _)
        (obimod_otensor Pu.obimod_cap (obimod_oid laws _)))) Pw.obimod_cap, wordRd_ocast,
      wordRd_otensor laws (obimod_oid laws _) (obimod_otensor Pu.obimod_cap (obimod_oid laws _)),
      wordRd_otensor laws Pu.obimod_cap (obimod_oid laws _)]
    word_glue
    simp only [wordRd_oid, eqToHom_refl, MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id,
      Category.id_comp]

/-- **A slot twist fixes the pairing**: it fixes the opened cup and cap. -/
def Fixed (P : OPairing laws u u') (g : R.Perms) : Prop :=
  otwist laws g P.cup = P.cup ∧ otwist laws g P.cap = P.cap

/-- The pairing of a letter is fixed by every twist. -/
theorem fixed_ofLetter (snake : R.Snake) (b : Fin R.letters) (g : R.Perms) : (ofLetter laws snake b).Fixed g :=
  ⟨otwist_ocup (laws := laws) g b, otwist_ocap (laws := laws) g b⟩

/-- Fixedness of a pairing under a twist is preserved by transporting it along equalities of words.
-/
theorem fixed_congr (P : OPairing laws u u') {u₂ u₂' : List (Fin R.letters)} (h : u₂ = u) (h' : u₂' = u')
    (g : R.Perms) (hP : P.Fixed g) : (P.congr h h').Fixed g :=
  by
    unfold Fixed congr
    rw [otwist_ocast, otwist_ocast, hP.1, hP.2]
    exact ⟨rfl, rfl⟩

/-- The tensor product of pairings fixed by a twist is fixed by it. -/
theorem fixed_tensor {w w' : List (Fin R.letters)} (Pu : OPairing laws u u') (Pw : OPairing laws w w') (g : R.Perms)
    (hu : Pu.Fixed g) (hw : Pw.Fixed g) : (Pu.tensor Pw).Fixed g := by
  constructor
  · unfold tensor
    dsimp only
    rw [otwist_ocast, otwist_ocomp laws g (leftLinear_otensor laws _ _), otwist_otensor, otwist_otensor,
      otwist_oid, otwist_oid, hw.1, otwist_ocast, hu.1]
  · unfold tensor
    dsimp only
    rw [otwist_ocomp laws g Pw.obimod_cap.1, hw.2, otwist_ocast, otwist_otensor, otwist_otensor, otwist_oid,
      otwist_oid, hu.2]

/-- **The adjoint of the mate of the reading of a slot twist** is the reading of the slot twist of the adjoint of
the bend, for pairings fixed by the twist. -/
theorem mateAdjoint_wordRd_otwist (Pu : OPairing laws u u') (Pv : OPairing laws v v') (g : R.Perms)
    (hu : Pu.Fixed g) (hv : Pv.Fixed g) {f : R.OMap u v} (hf : R.OBimod laws f) :
    mateAdjoint (wordDagger laws) Pu.P Pv.P (wordRd laws (otwist laws g f)) =
      wordRd laws (otwist laws g (oadj laws (obend Pu Pv f))) := by
  rw [mateAdjoint_wordRd Pu Pv (obimod_otwist laws g hf), otwist_oadj, otwist_obend Pu Pv g hu.1 hv.2]

end OPairing

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
