module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftLetters
public import SymPlGH.Evaluation.Odd.Structure.CableBraid
public import SymPlGH.Core.MonoidalUnitDaggerAlgebra

/-!
# The mixed braid of the whole lifts of realized vacua

Lemma 15.17 (the passage of a word through a word, by cabling), Lemma 15.16 (the
passages of the whole lifts are natural for the passages of the passed lifts: the mixed braid).

For realized vacua at a component with their laws in the corner:

* the crossing of two whole types is the cut, by both incidences, of the underlying crossing of the corner
  (`crossRd_cut`);
* the mixed braid relation of the corner, cut by the incidence of the first type and then by that of the second, is
  the passage of the crossing through a letter along the passages of the two types (`cross_passes_w`);
* so the passage of a whole type through the ambient word of another, with a letter before or after it, is natural
  for the passage of the other through the letter (`passPhys_natural_pass`, the law `pass_natural_pass`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Idempotents
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Decision.Spaces.Pair SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Odd.Structure (RangeCentre RangeVacua RangeBlockAt RangeBlock cutBy cab twoCable
  cutBy_comp cutBy_whiskerRight whiskerLeft_cutBy adjoint_cutBy twoCable_cutBy cutBy_smul)

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear Corner.monoidal

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- The cable through a single letter of passages supported on the projection is the passage. -/
theorem wcable_single {h : WordCat laws} {E : h ⟶ h} {p : ∀ c, h ⊗ (⟨[c]⟩ : WordCat laws) ⟶ ⟨[c]⟩ ⊗ h}
    (c : Fin R.letters) (hp : p c ≫ ((⟨[c]⟩ : WordCat laws) ◁ E) = p c) : wcable laws E p [c] = p c := by
  change cab (p c) ((ρ_ h).hom ≫ E ≫ (λ_ h).inv) = p c
  rw [Structure.cab_unit_right, show (ρ_ (⟨[c]⟩ : WordCat laws)).hom = 𝟙 _ from rfl,
    show (ρ_ (⟨[c]⟩ : WordCat laws)).inv = 𝟙 _ from rfl, MonoidalCategory.whiskerLeft_id,
    MonoidalCategory.id_whiskerRight, Category.id_comp, Category.comp_id, hp]

namespace RecordVacua

variable {X : RecordVacua laws}

/-- The two block cuts of a whole type, on its ambient word. -/
def qqRd (t : X.WT) : (⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws) ⟶ ⟨X.host t.1 ++ X.host t.1⟩ :=
  wordRd laws (X.Q t.1 t.2.1) ⊗ₘ wordRd laws (X.Q t.1 t.2.2.1)

/-- The crossing of two whole types, on their ambient words. -/
def crossRd (t t' : X.WT) : (⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws) ⊗ ⟨X.host t'.1 ++ X.host t'.1⟩ ⟶
    (⟨X.host t'.1 ++ X.host t'.1⟩ : WordCat laws) ⊗ ⟨X.host t.1 ++ X.host t.1⟩ :=
  wordRd laws (X.wholeLifts.cross t t')

/-- The passage of a whole type through a letter, on its ambient word. -/
def passRd (t : X.WT) (c : Fin R.letters) :
    (⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws) ⊗ ⟨[c]⟩ ⟶ (⟨[c]⟩ : WordCat laws) ⊗ ⟨X.host t.1 ++ X.host t.1⟩ :=
  wordRd laws (X.passR t c)

/-- The passage of the whole block of a type through a letter, on its ambient word. -/
def wpassRd (t : X.WT) (c : Fin R.letters) :
    (⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws) ⊗ ⟨[c]⟩ ⟶ (⟨[c]⟩ : WordCat laws) ⊗ ⟨X.host t.1 ++ X.host t.1⟩ :=
  wordRd laws (X.wpassR t.1 t.2.1 t.2.2.1 c)

/-- The passage reading of a type is the cut of its whole passage reading. -/
theorem passRd_cut (t : X.WT) (c : Fin R.letters) :
    X.passRd t c = cutBy (wordCentral laws (X.z_central t.1 t.2.2.2)) (X.wpassRd t c) :=
  wordRd_passR' t c

/-- The cuts by the incidences of two types commute. -/
theorem cutBy_swap (t t' : X.WT) {A B : WordCat laws} (f : A ⟶ B) :
    cutBy (wordCentral laws (X.z_central t'.1 t'.2.2.2)) (cutBy (wordCentral laws (X.z_central t.1 t.2.2.2)) f) =
      cutBy (wordCentral laws (X.z_central t.1 t.2.2.2)) (cutBy (wordCentral laws (X.z_central t'.1 t'.2.2.2)) f) :=
  Structure.cutBy_comm (SymPlGH.MonoidalUnit.scalar_comp_comm _ _) f

/-- The range projections of two whole types side by side are the cuts by both incidences of their block cuts. -/
theorem PP_cut (t t' : X.WT) : wordRd laws (X.projR t) ⊗ₘ wordRd laws (X.projR t') =
    cutBy (wordCentral laws (X.z_central t.1 t.2.2.2)) (cutBy (wordCentral laws (X.z_central t'.1 t'.2.2.2))
      (X.qqRd t ⊗ₘ X.qqRd t')) := by
  have h1 : wordRd laws (X.projR t) = cutBy (wordCentral laws (X.z_central t.1 t.2.2.2)) (X.qqRd t) :=
    wordRd_projR t
  have h2 : wordRd laws (X.projR t') = cutBy (wordCentral laws (X.z_central t'.1 t'.2.2.2)) (X.qqRd t') :=
    wordRd_projR t'
  rw [h1, h2, MonoidalCategory.tensorHom_def, cutBy_whiskerRight,
    whiskerLeft_cutBy (X.zW_comm t'.1 t'.2.2.2 (X.host t.1 ++ X.host t.1)), Structure.cutBy_comp_left,
    Structure.comp_cutBy, ← MonoidalCategory.tensorHom_def]

variable {Y : X.Vacua} (hY : Y.Laws)
include hY

/-- The underlying crossing of the corner is supported on the block cuts. -/
theorem wcm_full (t t' : X.WT) :
    (X.qqRd t ⊗ₘ X.qqRd t') ≫ wcm hY t t' ≫ (X.qqRd t' ⊗ₘ X.qqRd t) = wcm hY t t' := by
  have h := congrArg Corner.und
    ((Vacua.rv hY).wholeCrossMap_supp ⟨t.1, t.2.1⟩ ⟨t.1, t.2.2.1⟩ ⟨t'.1, t'.2.1⟩ ⟨t'.1, t'.2.2.1⟩)
  simp only [Corner.und_comp, Corner.und_tensorHom, Vacua.rv_bQ, und_cQ] at h
  exact h

/-- **The crossing of two whole types is the cut by both incidences of the underlying crossing of the corner.** -/
theorem crossRd_cut (t t' : X.WT) : X.crossRd t t' =
    cutBy (wordCentral laws (X.z_central t.1 t.2.2.2)) (cutBy (wordCentral laws (X.z_central t'.1 t'.2.2.2))
      (wcm hY t t')) := by
  show wordRd laws (X.wholeLifts.cross t t') = _
  rw [wordRd_cross hY, PP_cut, PP_cut]
  simp only [Structure.cutBy_comp_left, Structure.comp_cutBy]
  simp only [cutBy_swap t t', Structure.cutBy_cutBy (X.zW_idem t.1 t.2.2.2),
    Structure.cutBy_cutBy (X.zW_idem t'.1 t'.2.2.2)]
  rw [wcm_full hY]

/-- **The crossing of two whole types passes a letter along their passages** (the mixed braid relation, Lemma 15.16). -/
theorem cross_passes_w (t t' : X.WT) (c : Fin R.letters) :
    (X.crossRd t t' ▷ (⟨[c]⟩ : WordCat laws)) ≫
      (α_ (⟨X.host t'.1 ++ X.host t'.1⟩ : WordCat laws) ⟨X.host t.1 ++ X.host t.1⟩ ⟨[c]⟩).hom ≫
      ((⟨X.host t'.1 ++ X.host t'.1⟩ : WordCat laws) ◁ X.passRd t c) ≫
      (α_ (⟨X.host t'.1 ++ X.host t'.1⟩ : WordCat laws) ⟨[c]⟩ ⟨X.host t.1 ++ X.host t.1⟩).inv ≫
      (X.passRd t' c ▷ (⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws)) ≫
      (α_ (⟨[c]⟩ : WordCat laws) ⟨X.host t'.1 ++ X.host t'.1⟩ ⟨X.host t.1 ++ X.host t.1⟩).hom =
    (α_ (⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws) ⟨X.host t'.1 ++ X.host t'.1⟩ ⟨[c]⟩).hom ≫
      ((⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws) ◁ X.passRd t' c) ≫
      (α_ (⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws) ⟨[c]⟩ ⟨X.host t'.1 ++ X.host t'.1⟩).inv ≫
      (X.passRd t c ▷ (⟨X.host t'.1 ++ X.host t'.1⟩ : WordCat laws)) ≫
      (α_ (⟨[c]⟩ : WordCat laws) ⟨X.host t.1 ++ X.host t.1⟩ ⟨X.host t'.1 ++ X.host t'.1⟩).hom ≫
      ((⟨[c]⟩ : WordCat laws) ◁ X.crossRd t t') := by
  have h := (Vacua.letter hY c).wholeCrossMap_passes ⟨t.1, t.2.1⟩ ⟨t.1, t.2.2.1⟩ ⟨t'.1, t'.2.1⟩ ⟨t'.1, t'.2.2.1⟩
  have hW := rep_wholeMap hY c t.1 t.2.1 t.2.2.1
  have hW' := rep_wholeMap hY c t'.1 t'.2.1 t'.2.2.1
  have hB := X.cut_eq_of_rep
    (X.isCut_tensor (X.isCut_tensor (X.isCut_HH t.1 t.1) (X.isCut_HH t'.1 t'.1)) (X.isCut_K [c]))
    (Corner.rep_comp (Corner.rep_whiskerRight (Corner.rep_und _) _) (Corner.rep_comp (Corner.rep_associator_hom _ _ _)
      (Corner.rep_comp (Corner.rep_whiskerLeft _ hW) (Corner.rep_comp (Corner.rep_associator_inv _ _ _)
        (Corner.rep_comp (Corner.rep_whiskerRight hW' _) (Corner.rep_associator_hom _ _ _))))))
    (Corner.rep_comp (Corner.rep_comp (Corner.rep_associator_hom _ _ _) (Corner.rep_comp (Corner.rep_whiskerLeft _ hW')
      (Corner.rep_comp (Corner.rep_associator_inv _ _ _) (Corner.rep_comp (Corner.rep_whiskerRight hW _)
        (Corner.rep_associator_hom _ _ _))))) (Corner.rep_whiskerLeft _ (Corner.rep_und _)))
    h (X.oW_zW t.1 t.2.2.2)
  have hB' := congrArg (cutBy (wordCentral laws (X.z_central t'.1 t'.2.2.2))) hB
  simp only [cutBy_swap t t', Category.assoc] at hB'
  rw [crossRd_cut hY, passRd_cut t c, passRd_cut t' c]
  simp only [cutBy_whiskerRight, whiskerLeft_cutBy (X.zW_comm t.1 t.2.2.2 (X.host t'.1 ++ X.host t'.1)),
    whiskerLeft_cutBy (X.zW_comm t'.1 t'.2.2.2 (X.host t.1 ++ X.host t.1)),
    whiskerLeft_cutBy (X.zW_comm t.1 t.2.2.2 [c]), whiskerLeft_cutBy (X.zW_comm t'.1 t'.2.2.2 [c]),
    Structure.cutBy_comp_left, Structure.comp_cutBy]
  simp only [cutBy_swap t t', Structure.cutBy_cutBy (X.zW_idem t.1 t.2.2.2),
    Structure.cutBy_cutBy (X.zW_idem t'.1 t'.2.2.2)]
  exact hB'

/-- The word reading of the passage composed with the projection is the passage. -/
theorem Pw_out (t : X.WT) (c : Fin R.letters) :
    wordRd laws (X.passR t c) ≫ ((⟨[c]⟩ : WordCat laws) ◁ wordRd laws (X.projR t)) = wordRd laws (X.passR t c) := by
  rw [← Pw_unitary' hY, ← Category.assoc, Pw_unitary hY, Pw_supp hY]

/-- The passage of a whole type through the ambient word of another with a letter is natural for the passage of the
other through the letter, on the opened words. -/
theorem passPhys_pass_w (t t' : X.WT) (c : Fin R.letters) :
    ((⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws) ◁ wordRd laws (X.passR t' c)) ≫
      wcable laws (wordRd laws (X.projR t)) (fun c => wordRd laws (X.passR t c))
        ([c] ++ (X.host t'.1 ++ X.host t'.1)) =
    wcable laws (wordRd laws (X.projR t)) (fun c => wordRd laws (X.passR t c))
        ((X.host t'.1 ++ X.host t'.1) ++ [c]) ≫
      (wordRd laws (X.passR t' c) ▷ (⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws)) := by
  rw [wcable_append (Pt_idem hY t) (Pw_supp hY t) [c] (X.host t'.1 ++ X.host t'.1),
    wcable_append (Pt_idem hY t) (Pw_supp hY t) (X.host t'.1 ++ X.host t'.1) [c],
    wcable_single (p := fun c => wordRd laws (X.passR t c)) c (Pw_out hY t c)]
  exact Structure.cab_natural_of_braid (H := (⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws))
    (A := (⟨[c]⟩ : WordCat laws)) (Y := (⟨X.host t'.1 ++ X.host t'.1⟩ : WordCat laws))
    (q := wordRd laws (X.projR t')) (f := X.passRd t c)
    (g := wcable laws (wordRd laws (X.projR t)) (fun c => wordRd laws (X.passR t c)) (X.host t'.1 ++ X.host t'.1))
    (K := X.crossRd t t') (P := X.passRd t' c) (Pw_supp hY t' c) (Pw_out hY t' c) (K_eq_left hY t t').symm
    (K_eq_right hY t t').symm (cross_passes_w hY t t' c)

/-- **The passage of a whole type through the ambient word of another with a letter is natural for the passage of
the other through the letter** (the law `pass_natural_pass`, the mixed braid). -/
theorem passPhys_natural_pass (t t' : X.WT) (c : Fin R.letters) :
    ocomp laws (X.wholeLifts.passPhys t ([c] ++ X.wholeLifts.word t'))
        (otensor laws (oid laws (X.wholeLifts.word t)) (X.wholeLifts.pass t' c)) =
      ocomp laws (otensor laws (X.wholeLifts.pass t' c) (oid laws (X.wholeLifts.word t)))
        (X.wholeLifts.passPhys t (X.wholeLifts.word t' ++ [c])) := by
  have hL := X.obimod_passPhysW t ([c] ++ X.wholeLifts.word t')
  have hL' := X.obimod_passPhysW t (X.wholeLifts.word t' ++ [c])
  have hP := X.obimod_passR t' c
  refine wordRd_injective laws (obimod_ocomp hL (obimod_otensor (obimod_oid laws _) hP))
    (obimod_ocomp (obimod_otensor hP (obimod_oid laws _)) hL') ?_
  rw [wordRd_ocomp laws (obimod_otensor (obimod_oid laws _) hP) hL,
    wordRd_ocomp laws hL' (obimod_otensor hP (obimod_oid laws _)), wordRd_otensor laws (obimod_oid laws _) hP,
    wordRd_otensor laws hP (obimod_oid laws _), wordRd_oid, wordRd_passPhys, wordRd_passPhys,
    MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id]
  exact passPhys_pass_w hY t t' c

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
