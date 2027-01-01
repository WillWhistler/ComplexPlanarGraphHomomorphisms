module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftLetters
public import SymPlGH.Evaluation.Odd.Record.Whole.WholePasses

/-!
# Maps of words natural for the vacua pass the whole types

Lemma 15.16 (the projection rule on the passages of the whole lifts), Lemmas 15.16 and 15.17 (the passage of a whole
type is the cabling of the passages of its blocks).

For realized vacua at a component with their laws in the corner, a bimodule map between physical words natural for the
cable of a vacuum through the words is natural for the passage of every whole type built on the vacuum
(`passes_of_vcable`): a block restricts the cable of its vacuum (`bcable_eq`, `bcable_natural`), the passage of a
whole type is the cabling of the passages of its two blocks cut by its incidence (`L_natural`), and the range
projection of the type is absorbed on both sides.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Idempotents
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Decision.Spaces.Pair SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Odd.Structure (cutBy twoCable)

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear Corner.monoidal

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable {X : RecordVacua laws} {Y : X.Vacua} (hY : Y.Laws)
include hY

/-- **The cable of a block is the cable of its vacuum restricted to the block.** -/
theorem bcable_eq (v : X.V) (k : X.ι v) (x : List (Fin R.letters)) :
    wcable laws (wordRd laws (X.Q v k)) (fun c => wordRd laws (X.bpassR v k c)) x =
      (wordRd laws (X.Q v k) ▷ (⟨x⟩ : WordCat laws)) ≫
        wcable laws (wordRd laws (X.e v)) (fun c => wordRd laws (X.pass v c)) x := by
  simp only [wordRd_bpassR]
  exact wcable_restrict (wQ_e hY v k) (wQ_idem hY v k) (fun c => wp_cut hY v k c) x

/-- **A map of words natural for the cable of a vacuum is natural for the cables of its blocks.** -/
theorem bcable_natural (v : X.V) {x x' : List (Fin R.letters)} {J : (⟨x⟩ : WordCat laws) ⟶ ⟨x'⟩}
    (hJ : ((⟨X.host v⟩ : WordCat laws) ◁ J) ≫
        wcable laws (wordRd laws (X.e v)) (fun c => wordRd laws (X.pass v c)) x' =
      wcable laws (wordRd laws (X.e v)) (fun c => wordRd laws (X.pass v c)) x ≫
        (J ▷ (⟨X.host v⟩ : WordCat laws)))
    (k : X.ι v) :
    ((⟨X.host v⟩ : WordCat laws) ◁ J) ≫
        wcable laws (wordRd laws (X.Q v k)) (fun c => wordRd laws (X.bpassR v k c)) x' =
      wcable laws (wordRd laws (X.Q v k)) (fun c => wordRd laws (X.bpassR v k c)) x ≫
        (J ▷ (⟨X.host v⟩ : WordCat laws)) := by
  rw [bcable_eq hY, bcable_eq hY, ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc, hJ,
    Category.assoc]

/-- **A map of words natural for the cable of the vacuum of a whole type is natural for the passage of the type**:
the passage is the cabling of the passages of the two blocks, cut by the incidence. -/
theorem L_natural (t : X.WT) {x x' : List (Fin R.letters)} {J : (⟨x⟩ : WordCat laws) ⟶ ⟨x'⟩}
    (hJ : ((⟨X.host t.1⟩ : WordCat laws) ◁ J) ≫
        wcable laws (wordRd laws (X.e t.1)) (fun c => wordRd laws (X.pass t.1 c)) x' =
      wcable laws (wordRd laws (X.e t.1)) (fun c => wordRd laws (X.pass t.1 c)) x ≫
        (J ▷ (⟨X.host t.1⟩ : WordCat laws))) :
    ((⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws) ◁ J) ≫
        wcable laws (wordRd laws (X.projR t)) (fun c => wordRd laws (X.passR t c)) x' =
      wcable laws (wordRd laws (X.projR t)) (fun c => wordRd laws (X.passR t c)) x ≫
        (J ▷ (⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws)) := by
  rw [L_twoCable, L_twoCable, Structure.comp_cutBy, Structure.cutBy_comp_left]
  congr 1
  exact Structure.twoCable_natural J (bcable_natural hY t.1 hJ t.2.2.1) (bcable_natural hY t.1 hJ t.2.1)

/-- **A bimodule map of words natural for the cable of the vacuum of a whole type passes the type** (Lemma 15.16). -/
theorem passes_of_vcable (t : X.WT) {x x' : List (Fin R.letters)} {J : R.OMap x x'} (hJ : R.OBimod laws J)
    (hv : ocomp laws (X.vcable t.1 x') (otensor laws (oid laws (X.host t.1)) J) =
      ocomp laws (otensor laws J (oid laws (X.host t.1))) (X.vcable t.1 x)) :
    X.wholeLifts.PassesMap t J := by
  have hP := X.obimod_projR t
  have hvw : ((⟨X.host t.1⟩ : WordCat laws) ◁ wordRd laws J) ≫
      wcable laws (wordRd laws (X.e t.1)) (fun c => wordRd laws (X.pass t.1 c)) x' =
      wcable laws (wordRd laws (X.e t.1)) (fun c => wordRd laws (X.pass t.1 c)) x ≫
        (wordRd laws J ▷ (⟨X.host t.1⟩ : WordCat laws)) := by
    have h := congrArg (wordRd laws) hv
    rw [wordRd_ocomp laws (obimod_otensor (obimod_oid laws _) hJ) (X.obimod_vcable t.1 x'),
      wordRd_ocomp laws (X.obimod_vcable t.1 x) (obimod_otensor hJ (obimod_oid laws _)),
      wordRd_otensor laws (obimod_oid laws _) hJ, wordRd_otensor laws hJ (obimod_oid laws _), wordRd_oid,
      MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id, wordRd_vcable, wordRd_vcable] at h
    exact h
  have hw := L_natural hY t hvw
  unfold WholeLifts.PassesMap
  refine wordRd_injective laws (obimod_ocomp (X.obimod_passPhysW t x') (obimod_otensor hP hJ))
    (obimod_ocomp (obimod_otensor hJ hP) (X.obimod_passPhysW t x)) ?_
  rw [wordRd_ocomp laws (obimod_otensor hP hJ) (X.obimod_passPhysW t x'),
    wordRd_ocomp laws (X.obimod_passPhysW t x) (obimod_otensor hJ hP), wordRd_otensor laws hP hJ,
    wordRd_otensor laws hJ hP, wordRd_passPhys, wordRd_passPhys, MonoidalCategory.tensorHom_def',
    MonoidalCategory.tensorHom_def, Category.assoc, L_supp_left hY, hw, ← MonoidalCategory.whisker_exchange,
    reassoc_of% (L_supp_right hY t x)]

/-- **A bimodule map of words natural for the cables of all the vacua passes every whole type.** -/
theorem passes_of_vcables {x x' : List (Fin R.letters)} {J : R.OMap x x'} (hJ : R.OBimod laws J)
    (hv : ∀ v, ocomp laws (X.vcable v x') (otensor laws (oid laws (X.host v)) J) =
      ocomp laws (otensor laws J (oid laws (X.host v))) (X.vcable v x)) :
    ∀ t, X.wholeLifts.PassesMap t J :=
  fun t => passes_of_vcable hY t hJ (hv t.1)

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
