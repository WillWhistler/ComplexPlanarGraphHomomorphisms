module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftsCorner

@[expose] public section

attribute [local simp] Function.swap

/-!
# The crossings of the whole lifts of realized vacua

Lemma 15.17 (the passage of a word through a word, by cabling), Lemma 15.16 (the
crossings of the whole lifted vacua: the compressed passage of one through the ambient word of the other),
Lemma 15.17 (the cut by an incidence).

For realized vacua at a component with their laws in the corner:

* the laws of the corner read on the opened words: the block cuts, the unitarity and the block cuts of the crossings
  of the vacua and of their passages through the letters;
* the cable `Cv` of the passages of a vacuum through the host of another is unitary on the range of the vacuum and,
  by positivity of the opened words, commutes with the projection and with the block cuts of the passed host
  (`vcable_comm_right`), as it commutes with the block cuts of the passing vacuum (`vcable_comm_left`);
* `wholeCrossRead t t'`: the underlying crossing of the corner of two whole types, compressed by their range
  projections; the crossing of the whole lifts reads as it (`wordRd_cross`), so the self-crossing of a whole type
  reads as the self-passage of its whole lift (`wordRd_cross_self`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Idempotents
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Decision.Spaces.Pair SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Odd.Structure (RangeCentre RangeVacua RangeBlockAt RangeBlock cutBy cab twoCable
  cutL_idem cutL_tensor whiskerLeft_cutL)

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear Corner.monoidal

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-! ### Absorption of a projection of the unit -/

section Absorb

variable {o : 𝟙_ (WordCat laws) ⟶ 𝟙_ (WordCat laws)}

/-- A left action absorbed by `F` is absorbed by `F ≫ G`. -/
theorem absorb_comp {A B C : WordCat laws} {F : A ⟶ B} (hF : lact o A ≫ F = F) (G : B ⟶ C) :
    lact o A ≫ F ≫ G = F ≫ G := by
  rw [← Category.assoc, hF]

/-- A left action absorbed by `F` is absorbed by `F ▷ W`. -/
theorem absorb_whiskerRight {A B : WordCat laws} {F : A ⟶ B} (hF : lact o A ≫ F = F) (W : WordCat laws) :
    lact o (A ⊗ W) ≫ (F ▷ W) = F ▷ W := by
  rw [lact_tensor, ← MonoidalCategory.comp_whiskerRight, hF]

/-- A left action absorbed by `F` is absorbed by `F ⊗ G`. -/
theorem absorb_tensorHom {A B A' B' : WordCat laws} {F : A ⟶ B} (hF : lact o A ≫ F = F) (G : A' ⟶ B') :
    lact o (A ⊗ A') ≫ (F ⊗ₘ G) = F ⊗ₘ G := by
  rw [lact_tensor, MonoidalCategory.tensorHom_def, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, hF]

/-- A left action absorbed by `F` and the identity of `W` is absorbed by `W ◁ F`. -/
theorem absorb_whiskerLeft {W A B : WordCat laws} (hW : Chains.UnitCommutes o W) {F : A ⟶ B}
    (hF : lact o A ≫ F = F) : lact o (W ⊗ A) ≫ (W ◁ F) = W ◁ F := by
  have e : lact o W = ract o W := hW
  rw [lact_tensor, e, ← whiskerLeft_lact, ← MonoidalCategory.whiskerLeft_comp, hF]

/-- A self-adjoint left action absorbed by `F` is absorbed by its adjoint. -/
theorem absorb_adjoint (ho : (wordDagger laws).adjoint o = o) {A B : WordCat laws} {F : A ⟶ B}
    (hF : lact o A ≫ F = F) : lact o B ≫ (wordDagger laws).adjoint F = (wordDagger laws).adjoint F := by
  have hl : (wordDagger laws).adjoint (lact o B) = lact o B := Fine.adjoint_lact_of (D := wordDagger laws) ho B
  rw [← hl, ← (wordDagger laws).adjoint_comp, ← lact_natural, hF]

end Absorb

namespace RecordVacua

variable {X : RecordVacua laws}

/-! ### The laws of the corner on the opened words -/

/-- **Equal arrows of the corner have equal representatives** absorbing the component. -/
theorem eq_of_rep {A B : X.Cat} (hA : X.IsCut A) {φ ψ : A ⟶ B} {F G : A.obj.obj.X ⟶ B.obj.obj.X}
    (hφ : Corner.Rep φ F) (hψ : Corner.Rep ψ G) (hF : lact X.oW A.obj.obj.X ≫ F = F)
    (hG : lact X.oW A.obj.obj.X ≫ G = G) (h : φ = ψ) : F = G := by
  rw [← X.und_eq_of_rep hA hφ hF, ← X.und_eq_of_rep hA hψ hG, h]

/-- The adjoint of an arrow between cut objects is represented by the adjoint of a representative. -/
theorem rep_adjoint' {A B : X.Cat} (hA : X.IsCut A) (hB : X.IsCut B) {φ : A ⟶ B}
    {F : A.obj.obj.X ⟶ B.obj.obj.X} (hφ : Corner.Rep φ F) :
    Corner.Rep (X.dag.adjoint φ) ((wordDagger laws).adjoint F) :=
  Corner.rep_adjoint hφ (by rw [hA.1, hB.1]; exact lact_natural _ F)

variable (X)

/-- The vacuum corner represents the reading of the vacuum idempotent. -/
theorem rep_ce (v : X.V) : Corner.Rep (X.ce v) (wordRd laws (X.e v)) := X.rep_cMk _ _ _ _

/-- The vacuum idempotent absorbs the left action. -/
theorem supp_e (v : X.V) : lact X.oW (⟨X.host v⟩ : WordCat laws) ≫ wordRd laws (X.e v) = wordRd laws (X.e v) :=
  X.wordRd_supp (X.obimod_e v) (X.cut_e v)

/-- Every block projection absorbs the left action. -/
theorem supp_Q (v : X.V) (i : X.ι v) :
    lact X.oW (⟨X.host v⟩ : WordCat laws) ≫ wordRd laws (X.Q v i) = wordRd laws (X.Q v i) :=
  X.wordRd_supp (X.obimod_Q v i) (X.cut_Q v i)

/-- The vacuum crossing absorbs the left action. -/
theorem supp_vcross (v w : X.V) :
    lact X.oW (⟨X.host v ++ X.host w⟩ : WordCat laws) ≫ wordRd laws (X.vcross v w) = wordRd laws (X.vcross v w) :=
  X.wordRd_supp (X.obimod_vcross v w) (X.cut_vcross v w)

/-- The vacuum passage absorbs the left action. -/
theorem supp_pass (v : X.V) (c : Fin R.letters) :
    lact X.oW (⟨X.host v ++ [c]⟩ : WordCat laws) ≫ wordRd laws (X.pass v c) = wordRd laws (X.pass v c) :=
  X.wordRd_supp (X.obimod_pass v c) (X.cut_pass v c)

variable {X}

/-- The word reading of the vacuum cable is the word cable of the readings. -/
theorem wordRd_vcable (v : X.V) (x : List (Fin R.letters)) :
    wordRd laws (X.vcable v x) = wcable laws (wordRd laws (X.e v)) (fun c => wordRd laws (X.pass v c)) x :=
  wordRd_letterCable laws (X.obimod_e v) (X.obimod_pass v) x

/-- The crossing of two vacua is the cable of the first through the host of the second, compressed. -/
theorem wordRd_vcross (v w : X.V) : wordRd laws (X.vcross v w) =
    (wordRd laws (X.e v) ⊗ₘ wordRd laws (X.e w)) ≫
      wcable laws (wordRd laws (X.e v)) (fun c => wordRd laws (X.pass v c)) (X.host w) ≫
        (wordRd laws (X.e w) ⊗ₘ wordRd laws (X.e v)) := by
  unfold vcross vcable
  rw [wordRd_ocomp laws (obimod_ocomp (obimod_letterCable laws (X.obimod_e v) (X.obimod_pass v) _)
      (obimod_otensor (X.obimod_e v) (X.obimod_e w))) (obimod_otensor (X.obimod_e w) (X.obimod_e v)),
    wordRd_ocomp laws (obimod_otensor (X.obimod_e v) (X.obimod_e w))
      (obimod_letterCable laws (X.obimod_e v) (X.obimod_pass v) _),
    wordRd_otensor laws (X.obimod_e v) (X.obimod_e w), wordRd_otensor laws (X.obimod_e w) (X.obimod_e v),
    wordRd_letterCable laws (X.obimod_e v) (X.obimod_pass v), Category.assoc]

/-- Closes the bimodule conditions of composites of the maps of realized vacua. -/
local macro "obimod_rv" : tactic =>
  `(tactic| (repeat' (first
    | with_reducible apply obimod_ocomp | with_reducible apply obimod_otensor | with_reducible apply obimod_ocast
    | with_reducible apply obimod_oid | with_reducible apply RecordVacua.obimod_Q
    | with_reducible apply RecordVacua.obimod_pass | with_reducible apply RecordVacua.obimod_bpassR)))

/-- The word reading of the right block passage is the passage conjugated by the readings of the
    block projection on both sides. -/
theorem wordRd_bpassR (v : X.V) (k : X.ι v) (c : Fin R.letters) :
    wordRd laws (X.bpassR v k c) = (wordRd laws (X.Q v k) ▷ (⟨[c]⟩ : WordCat laws)) ≫ wordRd laws (X.pass v c) ≫
      ((⟨[c]⟩ : WordCat laws) ◁ wordRd laws (X.Q v k)) := by
  unfold bpassR
  simp (disch := obimod_rv) only [wordRd_ocomp, wordRd_otensor, wordRd_oid]
  rw [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom, Category.assoc]

/-- The word reading of the right whole passage at `i`, `j` is the two-cable of the readings of the
    right block passages at `j` and `i`. -/
theorem wordRd_wpassR (v : X.V) (i j : X.ι v) (c : Fin R.letters) :
    wordRd laws (X.wpassR v i j c) = twoCable (wordRd laws (X.bpassR v j c)) (wordRd laws (X.bpassR v i c)) := by
  unfold wpassR twoCable
  simp (disch := obimod_rv) only [wordRd_ocomp, wordRd_otensor, wordRd_ocast, wordRd_oid]
  simp only [eqToHom_refl, eqToHom_word_assoc, eqToHom_word_assoc_symm, Category.id_comp, Category.comp_id,
    MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom, Category.assoc]
  have e : (α_ (⟨[c]⟩ : WordCat laws) ⟨X.host v⟩ ⟨X.host v⟩).hom = 𝟙 _ := rfl
  rw [e, Category.comp_id]

/-- The word reading of a whole projection is the cut by the central word element of the tensor of
    the block readings. -/
theorem wordRd_projR (t : X.WT) : wordRd laws (X.projR t) = cutBy (wordCentral laws (X.z_central t.1 t.2.2.2))
    (wordRd laws (X.Q t.1 t.2.1) ⊗ₘ wordRd laws (X.Q t.1 t.2.2.1)) := by
  rw [projR, wordRd_ocut_eq (X.z_central _ _) (obimod_otensor (X.obimod_Q _ _) (X.obimod_Q _ _)),
    wordRd_otensor laws (X.obimod_Q _ _) (X.obimod_Q _ _)]

/-- The word reading of a whole passage is the two-cable of the readings of its two block passages,
    cut by the central element of the type. -/
theorem wordRd_passR (t : X.WT) (c : Fin R.letters) :
    wordRd laws (X.passR t c) = cutBy (wordCentral laws (X.z_central t.1 t.2.2.2))
      (twoCable (wordRd laws (X.bpassR t.1 t.2.2.1 c)) (wordRd laws (X.bpassR t.1 t.2.1 c))) := by
  rw [passR, wordRd_ocut_eq (X.z_central _ _) (X.obimod_wpassR _ _ _ _), wordRd_wpassR]

/-- Every whole projection is a bimodule map. -/
theorem obimod_projR (t : X.WT) : R.OBimod laws (X.projR t) :=
  obimod_ocut (X.z_central _ _) (obimod_otensor (X.obimod_Q _ _) (X.obimod_Q _ _))

/-- Every whole passage is a bimodule map. -/
theorem obimod_passR (t : X.WT) (c : Fin R.letters) : R.OBimod laws (X.passR t c) :=
  obimod_ocut (X.z_central _ _) (X.obimod_wpassR _ _ _ _)

/-- The central word element is idempotent. -/
theorem zW_idem (v : X.V) (d : X.Inc v) :
    wordCentral laws (X.z_central v d) ≫ wordCentral laws (X.z_central v d) = wordCentral laws (X.z_central v d) :=
  (X.incComp v d).oW_idem

/-- The central word element commutes with every word. -/
theorem zW_comm (v : X.V) (d : X.Inc v) (w : List (Fin R.letters)) :
    Chains.UnitCommutes (wordCentral laws (X.z_central v d)) (⟨w⟩ : WordCat laws) :=
  (X.incComp v d).unitCommutes_word w

variable {Y : X.Vacua} (hY : Y.Laws)
include hY

/-- The reading of the vacuum idempotent is idempotent. -/
theorem we_idem (v : X.V) : wordRd laws (X.e v) ≫ wordRd laws (X.e v) = wordRd laws (X.e v) := by
  have h := (Y.vac v).e_idem
  rw [Y.vac_e] at h
  exact X.eq_of_rep (X.isCut_H v) (Corner.rep_comp (X.rep_ce v) (X.rep_ce v)) (X.rep_ce v)
    (absorb_comp (X.supp_e v) _) (X.supp_e v) h

/-- The reading of the vacuum idempotent is self-adjoint. -/
theorem we_adj (v : X.V) : (wordDagger laws).adjoint (wordRd laws (X.e v)) = wordRd laws (X.e v) := by
  have h := (Y.vac v).e_adj
  rw [Y.vac_e] at h
  exact X.eq_of_rep (X.isCut_H v) (rep_adjoint' (X.isCut_H v) (X.isCut_H v) (X.rep_ce v)) (X.rep_ce v)
    (absorb_adjoint X.oW_adj (X.supp_e v)) (X.supp_e v) h

/-- The reading of a block projection is idempotent. -/
theorem wQ_idem (v : X.V) (i : X.ι v) : wordRd laws (X.Q v i) ≫ wordRd laws (X.Q v i) = wordRd laws (X.Q v i) := by
  have h := (Y.cuts v).idem i
  rw [Y.cuts_Q] at h
  exact X.eq_of_rep (X.isCut_H v) (Corner.rep_comp (X.rep_cQ v i) (X.rep_cQ v i)) (X.rep_cQ v i)
    (absorb_comp (X.supp_Q v i) _) (X.supp_Q v i) h

/-- The reading of a block projection absorbs the vacuum idempotent on the right. -/
theorem wQ_e (v : X.V) (i : X.ι v) : wordRd laws (X.Q v i) ≫ wordRd laws (X.e v) = wordRd laws (X.Q v i) := by
  have h := (Y.cuts v).supp i
  rw [Y.cuts_Q, Y.vac_e] at h
  exact X.eq_of_rep (X.isCut_H v) (Corner.rep_comp (X.rep_cQ v i) (X.rep_ce v)) (X.rep_cQ v i)
    (absorb_comp (X.supp_Q v i) _) (X.supp_Q v i) h

/-- The reading of a block projection absorbs the vacuum idempotent on the left. -/
theorem e_wQ (v : X.V) (i : X.ι v) : wordRd laws (X.e v) ≫ wordRd laws (X.Q v i) = wordRd laws (X.Q v i) := by
  have h := (Y.cuts v).e_Q i
  rw [Y.cuts_Q, Y.vac_e] at h
  exact X.eq_of_rep (X.isCut_H v) (Corner.rep_comp (X.rep_ce v) (X.rep_cQ v i)) (X.rep_cQ v i)
    (absorb_comp (X.supp_e v) _) (X.supp_Q v i) h

/-- The vacuum crossing moves a block projection from the right to the left. -/
theorem wvc_cut_right (v w : X.V) (j : X.ι w) :
    ((⟨X.host v⟩ : WordCat laws) ◁ wordRd laws (X.Q w j)) ≫ wordRd laws (X.vcross v w) =
      wordRd laws (X.vcross v w) ≫ (wordRd laws (X.Q w j) ▷ (⟨X.host v⟩ : WordCat laws)) := by
  have h := hY.cross_cut_right v w j
  rw [Y.cuts_Q] at h
  have hl : Corner.Rep ((X.H v ◁ X.cQ w j) ≫ X.ccross v w)
      (((⟨X.host v⟩ : WordCat laws) ◁ wordRd laws (X.Q w j)) ≫ wordRd laws (X.vcross v w)) :=
    Corner.rep_comp (Corner.rep_whiskerLeft (X.H v) (X.rep_cQ w j)) (X.rep_ccross v w)
  have hr : Corner.Rep (X.ccross v w ≫ (X.cQ w j ▷ X.H v))
      (wordRd laws (X.vcross v w) ≫ (wordRd laws (X.Q w j) ▷ (⟨X.host v⟩ : WordCat laws))) :=
    Corner.rep_comp (X.rep_ccross v w) (Corner.rep_whiskerRight (X.rep_cQ w j) (X.H v))
  exact X.eq_of_rep (X.isCut_HH v w) hl hr
    (absorb_comp (absorb_whiskerLeft (X.unitCommutes_word (X.host v)) (X.supp_Q w j)) _)
    (absorb_comp (X.supp_vcross v w) _) h

/-- The vacuum crossing is unitary on the vacuum idempotents. -/
theorem wvc_unitary (v w : X.V) :
    wordRd laws (X.vcross v w) ≫ (wordDagger laws).adjoint (wordRd laws (X.vcross v w)) =
      wordRd laws (X.e v) ⊗ₘ wordRd laws (X.e w) := by
  have h := hY.cross_unitary v w
  rw [Y.vac_e, Y.vac_e] at h
  exact X.eq_of_rep (X.isCut_HH v w)
    (Corner.rep_comp (X.rep_ccross v w) (rep_adjoint' (X.isCut_HH v w) (X.isCut_HH w v) (X.rep_ccross v w)))
    (Corner.rep_tensorHom (X.rep_ce v) (X.rep_ce w)) (absorb_comp (X.supp_vcross v w) _)
    (absorb_tensorHom (X.supp_e v) _) h

/-- The adjoint vacuum crossing is unitary on the vacuum idempotents. -/
theorem wvc_unitary' (v w : X.V) :
    (wordDagger laws).adjoint (wordRd laws (X.vcross v w)) ≫ wordRd laws (X.vcross v w) =
      wordRd laws (X.e w) ⊗ₘ wordRd laws (X.e v) := by
  have h := (Vacua.rv hY).cross_unitary' v w
  rw [Vacua.rv_vac, Vacua.rv_vac, Y.vac_e, Y.vac_e] at h
  exact X.eq_of_rep (X.isCut_HH w v)
    (Corner.rep_comp (rep_adjoint' (X.isCut_HH v w) (X.isCut_HH w v) (X.rep_ccross v w)) (X.rep_ccross v w))
    (Corner.rep_tensorHom (X.rep_ce w) (X.rep_ce v))
    (absorb_comp (absorb_adjoint X.oW_adj (X.supp_vcross v w)) _) (absorb_tensorHom (X.supp_e w) _) h

/-- The vacuum passage is unitary on the vacuum idempotent. -/
theorem wp_unitary (v : X.V) (c : Fin R.letters) :
    wordRd laws (X.pass v c) ≫ (wordDagger laws).adjoint (wordRd laws (X.pass v c)) =
      wordRd laws (X.e v) ▷ (⟨[c]⟩ : WordCat laws) := by
  have h := hY.pass_unitary c v
  rw [Y.vac_e] at h
  exact X.eq_of_rep (X.isCut_tensor (X.isCut_H v) (X.isCut_K _))
    (Corner.rep_comp (X.rep_cpass v c) (rep_adjoint' (X.isCut_tensor (X.isCut_H v) (X.isCut_K _))
      (X.isCut_tensor (X.isCut_K _) (X.isCut_H v)) (X.rep_cpass v c)))
    (Corner.rep_whiskerRight (X.rep_ce v) _) (absorb_comp (X.supp_pass v c) _)
    (absorb_whiskerRight (X.supp_e v) _) h

/-- The adjoint vacuum passage is unitary on the vacuum idempotent. -/
theorem wp_unitary' (v : X.V) (c : Fin R.letters) :
    (wordDagger laws).adjoint (wordRd laws (X.pass v c)) ≫ wordRd laws (X.pass v c) =
      (⟨[c]⟩ : WordCat laws) ◁ wordRd laws (X.e v) := by
  have h := hY.pass_unitary' c v
  rw [Y.vac_e] at h
  exact X.eq_of_rep (X.isCut_tensor (X.isCut_K _) (X.isCut_H v))
    (Corner.rep_comp (rep_adjoint' (X.isCut_tensor (X.isCut_H v) (X.isCut_K _))
      (X.isCut_tensor (X.isCut_K _) (X.isCut_H v)) (X.rep_cpass v c)) (X.rep_cpass v c))
    (Corner.rep_whiskerLeft _ (X.rep_ce v)) (absorb_comp (absorb_adjoint X.oW_adj (X.supp_pass v c)) _)
    (absorb_whiskerLeft (X.unitCommutes_word _) (X.supp_e v)) h

/-- The vacuum passage absorbs the vacuum idempotent. -/
theorem wp_supp (v : X.V) (c : Fin R.letters) :
    (wordRd laws (X.e v) ▷ (⟨[c]⟩ : WordCat laws)) ≫ wordRd laws (X.pass v c) = wordRd laws (X.pass v c) := by
  have h := hY.pass_supp c v
  rw [Y.vac_e] at h
  have hl : Corner.Rep ((X.ce v ▷ X.K [c]) ≫ X.cpass v c ≫ (X.K [c] ◁ X.ce v))
      ((wordRd laws (X.e v) ▷ (⟨[c]⟩ : WordCat laws)) ≫ wordRd laws (X.pass v c) ≫
        ((⟨[c]⟩ : WordCat laws) ◁ wordRd laws (X.e v))) :=
    Corner.rep_comp (Corner.rep_whiskerRight (X.rep_ce v) (X.K [c]))
      (Corner.rep_comp (X.rep_cpass v c) (Corner.rep_whiskerLeft (X.K [c]) (X.rep_ce v)))
  have e : (wordRd laws (X.e v) ▷ (⟨[c]⟩ : WordCat laws)) ≫ wordRd laws (X.pass v c) ≫
      ((⟨[c]⟩ : WordCat laws) ◁ wordRd laws (X.e v)) = wordRd laws (X.pass v c) :=
    X.eq_of_rep (X.isCut_tensor (X.isCut_H v) (X.isCut_K _)) hl (X.rep_cpass v c)
      (absorb_comp (absorb_whiskerRight (X.supp_e v) (⟨[c]⟩ : WordCat laws)) _) (X.supp_pass v c) h
  calc (wordRd laws (X.e v) ▷ (⟨[c]⟩ : WordCat laws)) ≫ wordRd laws (X.pass v c) =
        (wordRd laws (X.e v) ▷ (⟨[c]⟩ : WordCat laws)) ≫ ((wordRd laws (X.e v) ▷ (⟨[c]⟩ : WordCat laws)) ≫
          wordRd laws (X.pass v c) ≫ ((⟨[c]⟩ : WordCat laws) ◁ wordRd laws (X.e v))) := by rw [e]
    _ = _ := by rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight, we_idem hY, e]

/-- The vacuum passage moves a block projection past a letter. -/
theorem wp_cut (v : X.V) (i : X.ι v) (c : Fin R.letters) :
    (wordRd laws (X.Q v i) ▷ (⟨[c]⟩ : WordCat laws)) ≫ wordRd laws (X.pass v c) =
      wordRd laws (X.pass v c) ≫ ((⟨[c]⟩ : WordCat laws) ◁ wordRd laws (X.Q v i)) := by
  have h := hY.pass_cut c v i
  rw [Y.cuts_Q] at h
  have hl : Corner.Rep ((X.cQ v i ▷ X.K [c]) ≫ X.cpass v c)
      ((wordRd laws (X.Q v i) ▷ (⟨[c]⟩ : WordCat laws)) ≫ wordRd laws (X.pass v c)) :=
    Corner.rep_comp (Corner.rep_whiskerRight (X.rep_cQ v i) (X.K [c])) (X.rep_cpass v c)
  have hr : Corner.Rep (X.cpass v c ≫ (X.K [c] ◁ X.cQ v i))
      (wordRd laws (X.pass v c) ≫ ((⟨[c]⟩ : WordCat laws) ◁ wordRd laws (X.Q v i))) :=
    Corner.rep_comp (X.rep_cpass v c) (Corner.rep_whiskerLeft (X.K [c]) (X.rep_cQ v i))
  exact X.eq_of_rep (X.isCut_tensor (X.isCut_H v) (X.isCut_K _)) hl hr
    (absorb_comp (absorb_whiskerRight (X.supp_Q v i) (⟨[c]⟩ : WordCat laws)) _)
    (absorb_comp (X.supp_pass v c) _) h

/-! ### The cable of the passages of a vacuum through a host -/

/-- The vacuum cable is unitary on the vacuum idempotent. -/
theorem vcab_unitary (v : X.V) (x : List (Fin R.letters)) :
    wcable laws (wordRd laws (X.e v)) (fun c => wordRd laws (X.pass v c)) x ≫
      (wordDagger laws).adjoint (wcable laws (wordRd laws (X.e v)) (fun c => wordRd laws (X.pass v c)) x) =
      wordRd laws (X.e v) ▷ (⟨x⟩ : WordCat laws) :=
  wcable_unitary (we_idem hY v) (we_adj hY v) (fun c => wp_unitary hY v c) (fun c => wp_unitary' hY v c)
    (fun c => wp_supp hY v c) x

/-- The adjoint vacuum cable is unitary on the vacuum idempotent. -/
theorem vcab_unitary' (v : X.V) (x : List (Fin R.letters)) :
    (wordDagger laws).adjoint (wcable laws (wordRd laws (X.e v)) (fun c => wordRd laws (X.pass v c)) x) ≫
      wcable laws (wordRd laws (X.e v)) (fun c => wordRd laws (X.pass v c)) x =
      (⟨x⟩ : WordCat laws) ◁ wordRd laws (X.e v) :=
  wcable_unitary' (we_idem hY v) (we_adj hY v) (fun c => wp_unitary' hY v c) (fun c => wp_supp hY v c) x

/-- The vacuum cable absorbs the vacuum idempotent on the left. -/
theorem vcab_supp_left (v : X.V) (x : List (Fin R.letters)) :
    (wordRd laws (X.e v) ▷ (⟨x⟩ : WordCat laws)) ≫
      wcable laws (wordRd laws (X.e v)) (fun c => wordRd laws (X.pass v c)) x =
      wcable laws (wordRd laws (X.e v)) (fun c => wordRd laws (X.pass v c)) x :=
  wcable_supp (we_idem hY v) (fun c => wp_supp hY v c) x

/-- The vacuum cable absorbs the vacuum idempotent on the right. -/
theorem vcab_supp_right (v : X.V) (x : List (Fin R.letters)) :
    wcable laws (wordRd laws (X.e v)) (fun c => wordRd laws (X.pass v c)) x ≫
      ((⟨x⟩ : WordCat laws) ◁ wordRd laws (X.e v)) =
      wcable laws (wordRd laws (X.e v)) (fun c => wordRd laws (X.pass v c)) x := by
  rw [← vcab_unitary' hY, ← Category.assoc, vcab_unitary hY, vcab_supp_left hY]

/-- **The cable of a vacuum commutes with its block cuts.** -/
theorem vcab_comm_left (v : X.V) (i : X.ι v) (x : List (Fin R.letters)) :
    (wordRd laws (X.Q v i) ▷ (⟨x⟩ : WordCat laws)) ≫
      wcable laws (wordRd laws (X.e v)) (fun c => wordRd laws (X.pass v c)) x =
      wcable laws (wordRd laws (X.e v)) (fun c => wordRd laws (X.pass v c)) x ≫
        ((⟨x⟩ : WordCat laws) ◁ wordRd laws (X.Q v i)) :=
  wcable_comm_left (by rw [wQ_e hY, e_wQ hY]) (fun c => wp_cut hY v i c) x

/-- **Positivity**: the cable of a vacuum through the host of another commutes with the projection of the passed
vacuum. -/
theorem vcab_comm_e (v w : X.V) :
    ((⟨X.host v⟩ : WordCat laws) ◁ wordRd laws (X.e w)) ≫
      wcable laws (wordRd laws (X.e v)) (fun c => wordRd laws (X.pass v c)) (X.host w) =
      wcable laws (wordRd laws (X.e v)) (fun c => wordRd laws (X.pass v c)) (X.host w) ≫
        (wordRd laws (X.e w) ▷ (⟨X.host v⟩ : WordCat laws)) := by
  have hK : ((⟨X.host v⟩ : WordCat laws) ◁ wordRd laws (X.e w)) ≫
      wcable laws (wordRd laws (X.e v)) (fun c => wordRd laws (X.pass v c)) (X.host w) ≫
        (wordRd laws (X.e w) ▷ (⟨X.host v⟩ : WordCat laws)) = wordRd laws (X.vcross v w) := by
    rw [wordRd_vcross, MonoidalCategory.tensorHom_def' (wordRd laws (X.e v)), Category.assoc,
      reassoc_of% (vcab_supp_left hY v (X.host w)), MonoidalCategory.tensorHom_def' (wordRd laws (X.e w)),
      reassoc_of% (vcab_supp_right hY v (X.host w))]
  exact Structure.whiskerLeft_comp_eq_of_unitary (wordCat_eq_zero_of_comp_adjoint laws) (we_idem hY w)
    (we_adj hY w) (vcab_unitary hY v (X.host w)) (vcab_unitary' hY v (X.host w))
    (by rw [hK, wvc_unitary hY]) (by rw [hK, wvc_unitary' hY])

/-- The crossing of two vacua is the cable restricted to the projection of the passed vacuum. -/
theorem wordRd_vcross' (v w : X.V) : wordRd laws (X.vcross v w) =
    ((⟨X.host v⟩ : WordCat laws) ◁ wordRd laws (X.e w)) ≫
      wcable laws (wordRd laws (X.e v)) (fun c => wordRd laws (X.pass v c)) (X.host w) := by
  have he : (wordRd laws (X.e w) ▷ (⟨X.host v⟩ : WordCat laws)) ≫
      (wordRd laws (X.e w) ▷ (⟨X.host v⟩ : WordCat laws)) = wordRd laws (X.e w) ▷ (⟨X.host v⟩ : WordCat laws) := by
    rw [← MonoidalCategory.comp_whiskerRight, we_idem hY]
  rw [wordRd_vcross, MonoidalCategory.tensorHom_def' (wordRd laws (X.e v)), Category.assoc,
    reassoc_of% (vcab_supp_left hY v (X.host w)), MonoidalCategory.tensorHom_def' (wordRd laws (X.e w)),
    reassoc_of% (vcab_supp_right hY v (X.host w)), reassoc_of% (vcab_comm_e hY v w), he, vcab_comm_e hY v w]

/-- **The cable of a vacuum through the host of another commutes with the block cuts of the passed vacuum.** -/
theorem vcab_comm_right (v w : X.V) (j : X.ι w) :
    ((⟨X.host v⟩ : WordCat laws) ◁ wordRd laws (X.Q w j)) ≫
      wcable laws (wordRd laws (X.e v)) (fun c => wordRd laws (X.pass v c)) (X.host w) =
      wcable laws (wordRd laws (X.e v)) (fun c => wordRd laws (X.pass v c)) (X.host w) ≫
        (wordRd laws (X.Q w j) ▷ (⟨X.host v⟩ : WordCat laws)) := by
  have h1 : ((⟨X.host v⟩ : WordCat laws) ◁ wordRd laws (X.Q w j)) ≫
      wcable laws (wordRd laws (X.e v)) (fun c => wordRd laws (X.pass v c)) (X.host w) =
      ((⟨X.host v⟩ : WordCat laws) ◁ wordRd laws (X.Q w j)) ≫ wordRd laws (X.vcross v w) := by
    rw [wordRd_vcross' hY, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, wQ_e hY]
  have h2 : wordRd laws (X.vcross v w) ≫ (wordRd laws (X.Q w j) ▷ (⟨X.host v⟩ : WordCat laws)) =
      wcable laws (wordRd laws (X.e v)) (fun c => wordRd laws (X.pass v c)) (X.host w) ≫
        (wordRd laws (X.Q w j) ▷ (⟨X.host v⟩ : WordCat laws)) := by
    rw [wordRd_vcross' hY, Category.assoc, reassoc_of% (vcab_comm_e hY v w), ← MonoidalCategory.comp_whiskerRight,
      e_wQ hY]
  rw [h1, wvc_cut_right hY, h2]

/-! ### The crossing of two whole types -/

/-- **The underlying crossing of two whole blocks of the corner** is represented by the two-block passage of the
cables of the block crossings. -/
theorem rep_wholeCrossMap (v : X.V) (i j : X.ι v) (w : X.V) (i' j' : X.ι w) :
    Corner.Rep ((Vacua.rv hY).wholeCrossMap ⟨v, i⟩ ⟨v, j⟩ ⟨w, i'⟩ ⟨w, j'⟩)
      (twoCable (cab ((wordRd laws (X.Q v j) ⊗ₘ wordRd laws (X.Q w i')) ≫ wordRd laws (X.vcross v w))
          ((wordRd laws (X.Q v j) ⊗ₘ wordRd laws (X.Q w j')) ≫ wordRd laws (X.vcross v w)))
        (cab ((wordRd laws (X.Q v i) ⊗ₘ wordRd laws (X.Q w i')) ≫ wordRd laws (X.vcross v w))
          ((wordRd laws (X.Q v i) ⊗ₘ wordRd laws (X.Q w j')) ≫ wordRd laws (X.vcross v w))) :) := by
  rw [RangeVacua.wholeCrossMap_eq]
  simp only [RangeVacua.bCross, Vacua.rv_bQ]
  have hb : ∀ (k : X.ι v) (l : X.ι w), Corner.Rep ((X.cQ v k ⊗ₘ X.cQ w l) ≫ X.ccross v w)
      ((wordRd laws (X.Q v k) ⊗ₘ wordRd laws (X.Q w l)) ≫ wordRd laws (X.vcross v w)) :=
    fun k l => Corner.rep_comp (Corner.rep_tensorHom (X.rep_cQ v k) (X.rep_cQ w l)) (X.rep_ccross v w)
  unfold twoCable cab
  exact Corner.rep_comp (Corner.rep_associator_hom _ _ _) (Corner.rep_comp (Corner.rep_whiskerLeft _
    (Corner.rep_comp (Corner.rep_associator_inv _ _ _) (Corner.rep_comp (Corner.rep_whiskerRight (hb j i') _)
      (Corner.rep_comp (Corner.rep_associator_hom _ _ _) (Corner.rep_comp (Corner.rep_whiskerLeft _ (hb j j'))
        (Corner.rep_associator_inv _ _ _))))))
    (Corner.rep_comp (Corner.rep_associator_inv _ _ _) (Corner.rep_comp (Corner.rep_whiskerRight
      (Corner.rep_comp (Corner.rep_associator_inv _ _ _) (Corner.rep_comp (Corner.rep_whiskerRight (hb i i') _)
        (Corner.rep_comp (Corner.rep_associator_hom _ _ _) (Corner.rep_comp (Corner.rep_whiskerLeft _ (hb i j'))
          (Corner.rep_associator_inv _ _ _))))) _) (Corner.rep_associator_hom _ _ _))))

/-! ### The range projections of the whole types on the opened words -/

/-- The whole projection absorbs the block projections. -/
theorem Pt_QQ (t : X.WT) : wordRd laws (X.projR t) ≫ (wordRd laws (X.Q t.1 t.2.1) ⊗ₘ wordRd laws (X.Q t.1 t.2.2.1)) =
    wordRd laws (X.projR t) := by
  have hQQ : (wordRd laws (X.Q t.1 t.2.1) ⊗ₘ wordRd laws (X.Q t.1 t.2.2.1)) ≫
      (wordRd laws (X.Q t.1 t.2.1) ⊗ₘ wordRd laws (X.Q t.1 t.2.2.1)) =
      wordRd laws (X.Q t.1 t.2.1) ⊗ₘ wordRd laws (X.Q t.1 t.2.2.1) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, wQ_idem hY, wQ_idem hY]
  rw [wordRd_projR, cutBy, Category.assoc, Chains.unitLeft_natural, reassoc_of% hQQ]

/-- The whole projection absorbs the central unit. -/
theorem uL_Pt (t : X.WT) : Chains.unitLeft (wordCentral laws (X.z_central t.1 t.2.2.2))
    (⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws) ≫ wordRd laws (X.projR t) = wordRd laws (X.projR t) := by
  rw [wordRd_projR, cutBy, ← Category.assoc, Chains.unitLeft_natural, Category.assoc, cutL_idem (X.zW_idem _ _)]

/-- The whole projection absorbs the left action. -/
theorem lact_Pt (t : X.WT) :
    lact X.oW (⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws) ≫ wordRd laws (X.projR t) = wordRd laws (X.projR t) := by
  rw [wordRd_projR, cutBy]
  exact absorb_comp (absorb_tensorHom (X.supp_Q _ _) _) _

/-- The whole projection is idempotent. -/
theorem Pt_idem (t : X.WT) : wordRd laws (X.projR t) ≫ wordRd laws (X.projR t) = wordRd laws (X.projR t) := by
  have h := (wholeAt hY t).e_idem
  rwa [wholeAt_e] at h

/-- The cut by the incidence of the second type on the target is absorbed by the range projections. -/
theorem cutBy_PP (t t' : X.WT) {A : WordCat laws}
    (f : A ⟶ (⟨X.host t'.1 ++ X.host t'.1⟩ : WordCat laws) ⊗ ⟨X.host t.1 ++ X.host t.1⟩) :
    cutBy (wordCentral laws (X.z_central t.1 t.2.2.2)) f ≫
      (wordRd laws (X.projR t') ⊗ₘ wordRd laws (X.projR t)) =
        f ≫ (wordRd laws (X.projR t') ⊗ₘ wordRd laws (X.projR t)) := by
  have hc : Chains.unitLeft (wordCentral laws (X.z_central t.1 t.2.2.2))
      ((⟨X.host t'.1 ++ X.host t'.1⟩ : WordCat laws) ⊗ ⟨X.host t.1 ++ X.host t.1⟩) =
      (⟨X.host t'.1 ++ X.host t'.1⟩ : WordCat laws) ◁
        Chains.unitLeft (wordCentral laws (X.z_central t.1 t.2.2.2)) ⟨X.host t.1 ++ X.host t.1⟩ := by
    rw [cutL_tensor, whiskerLeft_cutL,
      (show Chains.unitLeft (wordCentral laws (X.z_central t.1 t.2.2.2)) (⟨X.host t'.1 ++ X.host t'.1⟩ : WordCat laws) =
        Chains.unitRight (wordCentral laws (X.z_central t.1 t.2.2.2)) ⟨X.host t'.1 ++ X.host t'.1⟩ from
        X.zW_comm _ _ _)]
  rw [cutBy, Category.assoc, hc, ← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
    Category.id_comp, uL_Pt hY]

/-- The tensor of two whole projections absorbs the left action. -/
theorem PP_lact (t t' : X.WT) : (wordRd laws (X.projR t) ⊗ₘ wordRd laws (X.projR t')) ≫
    lact X.oW ((⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws) ⊗ ⟨X.host t'.1 ++ X.host t'.1⟩) =
    wordRd laws (X.projR t) ⊗ₘ wordRd laws (X.projR t') := by
  rw [← lact_natural]
  exact absorb_tensorHom (lact_Pt hY t) _

/-- The tensor of two whole projections absorbs the inner projection. -/
theorem PP_Pin (t t' : X.WT) : (wordRd laws (X.projR t) ⊗ₘ wordRd laws (X.projR t')) ≫
    ((wordRd laws (X.Q t.1 t.2.1) ⊗ₘ wordRd laws (X.Q t.1 t.2.2.1)) ⊗ₘ
      (wordRd laws (X.Q t'.1 t'.2.1) ⊗ₘ wordRd laws (X.Q t'.1 t'.2.2.1))) =
    wordRd laws (X.projR t) ⊗ₘ wordRd laws (X.projR t') := by
  rw [MonoidalCategory.tensorHom_comp_tensorHom, Pt_QQ hY, Pt_QQ hY]

/-- The tensor of two whole projections absorbs the tensor of block projections. -/
theorem PP_QQW (t t' : X.WT) : (wordRd laws (X.projR t) ⊗ₘ wordRd laws (X.projR t')) ≫
    ((wordRd laws (X.Q t.1 t.2.1) ⊗ₘ wordRd laws (X.Q t.1 t.2.2.1)) ▷ (⟨X.host t'.1 ++ X.host t'.1⟩ : WordCat laws)) =
    wordRd laws (X.projR t) ⊗ₘ wordRd laws (X.projR t') := by
  rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom, Pt_QQ hY, Category.comp_id]

/-- The cut block crossings of the cable of a vacuum and of the crossing agree. -/
theorem QQ_vcab (v : X.V) (k : X.ι v) (w : X.V) (l : X.ι w) :
    (wordRd laws (X.Q v k) ⊗ₘ wordRd laws (X.Q w l)) ≫
      wcable laws (wordRd laws (X.e v)) (fun c => wordRd laws (X.pass v c)) (X.host w) =
    (wordRd laws (X.Q v k) ⊗ₘ wordRd laws (X.Q w l)) ≫ wordRd laws (X.vcross v w) := by
  rw [wordRd_vcross' hY, ← Category.assoc, ← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
    Category.comp_id, wQ_e hY]

/-- **The underlying crossing of the corner of two whole types**, on the opened words. -/
def wcm (t t' : X.WT) : (⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws) ⊗ ⟨X.host t'.1 ++ X.host t'.1⟩ ⟶
    (⟨X.host t'.1 ++ X.host t'.1⟩ : WordCat laws) ⊗ ⟨X.host t.1 ++ X.host t.1⟩ :=
  Corner.und ((Vacua.rv hY).wholeCrossMap ⟨t.1, t.2.1⟩ ⟨t.1, t.2.2.1⟩ ⟨t'.1, t'.2.1⟩ ⟨t'.1, t'.2.2.1⟩)

/-- The tensor of two whole projections expands through the vacuum crossing. -/
theorem PP_und (t t' : X.WT) : (wordRd laws (X.projR t) ⊗ₘ wordRd laws (X.projR t')) ≫ wcm hY t t' =
    (wordRd laws (X.projR t) ⊗ₘ wordRd laws (X.projR t')) ≫
      twoCable (cab ((wordRd laws (X.Q t.1 t.2.2.1) ⊗ₘ wordRd laws (X.Q t'.1 t'.2.1)) ≫
          wordRd laws (X.vcross t.1 t'.1))
          ((wordRd laws (X.Q t.1 t.2.2.1) ⊗ₘ wordRd laws (X.Q t'.1 t'.2.2.1)) ≫ wordRd laws (X.vcross t.1 t'.1)))
        (cab ((wordRd laws (X.Q t.1 t.2.1) ⊗ₘ wordRd laws (X.Q t'.1 t'.2.1)) ≫ wordRd laws (X.vcross t.1 t'.1))
          ((wordRd laws (X.Q t.1 t.2.1) ⊗ₘ wordRd laws (X.Q t'.1 t'.2.2.1)) ≫ wordRd laws (X.vcross t.1 t'.1))) := by
  have hU := rep_wholeCrossMap hY t.1 t.2.1 t.2.2.1 t'.1 t'.2.1 t'.2.2.1
  unfold Corner.Rep at hU
  unfold wcm
  rw [hU, (X.isCut_tensor (X.isCut_HH t.1 t.1) (X.isCut_HH t'.1 t'.1)).1]
  exact (Category.assoc _ _ _).symm.trans (congrArg (fun g => g ≫ _) (PP_lact hY t t'))

/-- The passage of a whole type through the ambient word of another, compressed, is the compressed two-block passage
of the cables of its vacuum. -/
theorem cross_cable (t t' : X.WT) :
    (wordRd laws (X.projR t) ⊗ₘ wordRd laws (X.projR t')) ≫
      wcable laws (wordRd laws (X.projR t)) (fun c => wordRd laws (X.passR t c)) (X.host t'.1 ++ X.host t'.1) ≫
        (wordRd laws (X.projR t') ⊗ₘ wordRd laws (X.projR t)) =
    (wordRd laws (X.projR t) ⊗ₘ wordRd laws (X.projR t')) ≫
      twoCable (cab (wcable laws (wordRd laws (X.e t.1)) (fun c => wordRd laws (X.pass t.1 c)) (X.host t'.1))
          (wcable laws (wordRd laws (X.e t.1)) (fun c => wordRd laws (X.pass t.1 c)) (X.host t'.1)))
        (cab (wcable laws (wordRd laws (X.e t.1)) (fun c => wordRd laws (X.pass t.1 c)) (X.host t'.1))
          (wcable laws (wordRd laws (X.e t.1)) (fun c => wordRd laws (X.pass t.1 c)) (X.host t'.1))) ≫
        (wordRd laws (X.projR t') ⊗ₘ wordRd laws (X.projR t)) := by
  have hL : wcable laws (wordRd laws (X.projR t)) (fun c => wordRd laws (X.passR t c))
      (X.host t'.1 ++ X.host t'.1) = cutBy (wordCentral laws (X.z_central t.1 t.2.2.2))
        (((wordRd laws (X.Q t.1 t.2.1) ⊗ₘ wordRd laws (X.Q t.1 t.2.2.1)) ▷
          (⟨X.host t'.1 ++ X.host t'.1⟩ : WordCat laws)) ≫
          twoCable (cab (wcable laws (wordRd laws (X.e t.1)) (fun c => wordRd laws (X.pass t.1 c)) (X.host t'.1))
              (wcable laws (wordRd laws (X.e t.1)) (fun c => wordRd laws (X.pass t.1 c)) (X.host t'.1)))
            (cab (wcable laws (wordRd laws (X.e t.1)) (fun c => wordRd laws (X.pass t.1 c)) (X.host t'.1))
              (wcable laws (wordRd laws (X.e t.1)) (fun c => wordRd laws (X.pass t.1 c)) (X.host t'.1)))) := by
    simp only [wordRd_projR, wordRd_passR]
    rw [wcable_cutBy (X.zW_idem _ _) (X.zW_comm _ _), wcable_twoCable]
    simp only [wordRd_bpassR]
    rw [wcable_restrict (wQ_e hY _ _) (wQ_idem hY _ _) (fun c => wp_cut hY _ _ c),
      wcable_restrict (wQ_e hY _ _) (wQ_idem hY _ _) (fun c => wp_cut hY _ _ c),
      ← Structure.whiskerRight_twoCable, wcable_append (we_idem hY _) (fun c => wp_supp hY _ c)]
  rw [hL, cutBy_PP hY, Category.assoc, ← Category.assoc (wordRd laws (X.projR t) ⊗ₘ wordRd laws (X.projR t')),
    PP_QQW hY]

/-- **The compressed two-block passage of the cables is the compressed underlying crossing of the corner.** -/
theorem cross_core (t t' : X.WT) :
    (wordRd laws (X.projR t) ⊗ₘ wordRd laws (X.projR t')) ≫
      twoCable (cab (wcable laws (wordRd laws (X.e t.1)) (fun c => wordRd laws (X.pass t.1 c)) (X.host t'.1))
          (wcable laws (wordRd laws (X.e t.1)) (fun c => wordRd laws (X.pass t.1 c)) (X.host t'.1)))
        (cab (wcable laws (wordRd laws (X.e t.1)) (fun c => wordRd laws (X.pass t.1 c)) (X.host t'.1))
          (wcable laws (wordRd laws (X.e t.1)) (fun c => wordRd laws (X.pass t.1 c)) (X.host t'.1))) ≫
        (wordRd laws (X.projR t') ⊗ₘ wordRd laws (X.projR t)) =
    (wordRd laws (X.projR t) ⊗ₘ wordRd laws (X.projR t')) ≫
      twoCable (cab ((wordRd laws (X.Q t.1 t.2.2.1) ⊗ₘ wordRd laws (X.Q t'.1 t'.2.1)) ≫
          wordRd laws (X.vcross t.1 t'.1))
          ((wordRd laws (X.Q t.1 t.2.2.1) ⊗ₘ wordRd laws (X.Q t'.1 t'.2.2.1)) ≫ wordRd laws (X.vcross t.1 t'.1)))
        (cab ((wordRd laws (X.Q t.1 t.2.1) ⊗ₘ wordRd laws (X.Q t'.1 t'.2.1)) ≫ wordRd laws (X.vcross t.1 t'.1))
          ((wordRd laws (X.Q t.1 t.2.1) ⊗ₘ wordRd laws (X.Q t'.1 t'.2.2.1)) ≫ wordRd laws (X.vcross t.1 t'.1))) ≫
        (wordRd laws (X.projR t') ⊗ₘ wordRd laws (X.projR t)) := by
  have hcomp := Structure.twoCable_compress (wQ_idem hY t.1 t.2.1) (wQ_idem hY t.1 t.2.2.1)
    (wQ_idem hY t'.1 t'.2.1) (wQ_idem hY t'.1 t'.2.2.1)
    (fYA := wcable laws (wordRd laws (X.e t.1)) (fun c => wordRd laws (X.pass t.1 c)) (X.host t'.1))
    (fYB := wcable laws (wordRd laws (X.e t.1)) (fun c => wordRd laws (X.pass t.1 c)) (X.host t'.1))
    (fXA := wcable laws (wordRd laws (X.e t.1)) (fun c => wordRd laws (X.pass t.1 c)) (X.host t'.1))
    (wcable laws (wordRd laws (X.e t.1)) (fun c => wordRd laws (X.pass t.1 c)) (X.host t'.1))
    (vcab_comm_left hY t.1 t.2.2.1 _) (vcab_comm_left hY t.1 t.2.1 _) (vcab_comm_right hY t.1 t'.1 t'.2.1)
    (vcab_comm_right hY t.1 t'.1 t'.2.2.1)
  simp only [QQ_vcab hY] at hcomp
  calc _ = ((wordRd laws (X.projR t) ⊗ₘ wordRd laws (X.projR t')) ≫
      ((wordRd laws (X.Q t.1 t.2.1) ⊗ₘ wordRd laws (X.Q t.1 t.2.2.1)) ⊗ₘ
      (wordRd laws (X.Q t'.1 t'.2.1) ⊗ₘ wordRd laws (X.Q t'.1 t'.2.2.1)))) ≫
      twoCable (cab (wcable laws (wordRd laws (X.e t.1)) (fun c => wordRd laws (X.pass t.1 c)) (X.host t'.1))
          (wcable laws (wordRd laws (X.e t.1)) (fun c => wordRd laws (X.pass t.1 c)) (X.host t'.1)))
        (cab (wcable laws (wordRd laws (X.e t.1)) (fun c => wordRd laws (X.pass t.1 c)) (X.host t'.1))
          (wcable laws (wordRd laws (X.e t.1)) (fun c => wordRd laws (X.pass t.1 c)) (X.host t'.1))) ≫
        (wordRd laws (X.projR t') ⊗ₘ wordRd laws (X.projR t)) := by rw [PP_Pin hY t t']
    _ = (wordRd laws (X.projR t) ⊗ₘ wordRd laws (X.projR t')) ≫
      (((wordRd laws (X.Q t.1 t.2.1) ⊗ₘ wordRd laws (X.Q t.1 t.2.2.1)) ⊗ₘ
      (wordRd laws (X.Q t'.1 t'.2.1) ⊗ₘ wordRd laws (X.Q t'.1 t'.2.2.1))) ≫
      twoCable (cab (wcable laws (wordRd laws (X.e t.1)) (fun c => wordRd laws (X.pass t.1 c)) (X.host t'.1))
          (wcable laws (wordRd laws (X.e t.1)) (fun c => wordRd laws (X.pass t.1 c)) (X.host t'.1)))
        (cab (wcable laws (wordRd laws (X.e t.1)) (fun c => wordRd laws (X.pass t.1 c)) (X.host t'.1))
          (wcable laws (wordRd laws (X.e t.1)) (fun c => wordRd laws (X.pass t.1 c)) (X.host t'.1)))) ≫
        (wordRd laws (X.projR t') ⊗ₘ wordRd laws (X.projR t)) := by simp only [Category.assoc]
    _ = (wordRd laws (X.projR t) ⊗ₘ wordRd laws (X.projR t')) ≫
      (((wordRd laws (X.Q t.1 t.2.1) ⊗ₘ wordRd laws (X.Q t.1 t.2.2.1)) ⊗ₘ
      (wordRd laws (X.Q t'.1 t'.2.1) ⊗ₘ wordRd laws (X.Q t'.1 t'.2.2.1))) ≫
      twoCable (cab ((wordRd laws (X.Q t.1 t.2.2.1) ⊗ₘ wordRd laws (X.Q t'.1 t'.2.1)) ≫
          wordRd laws (X.vcross t.1 t'.1))
          ((wordRd laws (X.Q t.1 t.2.2.1) ⊗ₘ wordRd laws (X.Q t'.1 t'.2.2.1)) ≫ wordRd laws (X.vcross t.1 t'.1)))
        (cab ((wordRd laws (X.Q t.1 t.2.1) ⊗ₘ wordRd laws (X.Q t'.1 t'.2.1)) ≫ wordRd laws (X.vcross t.1 t'.1))
          ((wordRd laws (X.Q t.1 t.2.1) ⊗ₘ wordRd laws (X.Q t'.1 t'.2.2.1)) ≫ wordRd laws (X.vcross t.1 t'.1)))) ≫
        (wordRd laws (X.projR t') ⊗ₘ wordRd laws (X.projR t)) := by rw [hcomp]
    _ = ((wordRd laws (X.projR t) ⊗ₘ wordRd laws (X.projR t')) ≫
      ((wordRd laws (X.Q t.1 t.2.1) ⊗ₘ wordRd laws (X.Q t.1 t.2.2.1)) ⊗ₘ
      (wordRd laws (X.Q t'.1 t'.2.1) ⊗ₘ wordRd laws (X.Q t'.1 t'.2.2.1)))) ≫
      twoCable (cab ((wordRd laws (X.Q t.1 t.2.2.1) ⊗ₘ wordRd laws (X.Q t'.1 t'.2.1)) ≫
          wordRd laws (X.vcross t.1 t'.1))
          ((wordRd laws (X.Q t.1 t.2.2.1) ⊗ₘ wordRd laws (X.Q t'.1 t'.2.2.1)) ≫ wordRd laws (X.vcross t.1 t'.1)))
        (cab ((wordRd laws (X.Q t.1 t.2.1) ⊗ₘ wordRd laws (X.Q t'.1 t'.2.1)) ≫ wordRd laws (X.vcross t.1 t'.1))
          ((wordRd laws (X.Q t.1 t.2.1) ⊗ₘ wordRd laws (X.Q t'.1 t'.2.2.1)) ≫ wordRd laws (X.vcross t.1 t'.1))) ≫
        (wordRd laws (X.projR t') ⊗ₘ wordRd laws (X.projR t)) := by simp only [Category.assoc]
    _ = _ := by rw [PP_Pin hY t t']

/-- **The crossing of two whole lifts reads as the underlying crossing of the corner**, compressed by the range
projections (Lemma 15.16). -/
theorem wordRd_cross (t t' : X.WT) :
    wordRd laws (X.wholeLifts.cross t t') = (wordRd laws (X.projR t) ⊗ₘ wordRd laws (X.projR t')) ≫
      wcm hY t t' ≫ (wordRd laws (X.projR t') ⊗ₘ wordRd laws (X.projR t)) := by
  have hc : wordRd laws (X.wholeLifts.cross t t') = (wordRd laws (X.projR t) ⊗ₘ wordRd laws (X.projR t')) ≫
      wcable laws (wordRd laws (X.projR t)) (fun c => wordRd laws (X.passR t c)) (X.host t'.1 ++ X.host t'.1) ≫
        (wordRd laws (X.projR t') ⊗ₘ wordRd laws (X.projR t)) := by
    change wordRd laws (ocomp laws (otensor laws (X.projR t') (X.projR t))
      (ocomp laws (letterCable laws (X.projR t) (X.passR t) (X.host t'.1 ++ X.host t'.1))
        (otensor laws (X.projR t) (X.projR t')))) = _
    rw [wordRd_ocomp laws (obimod_ocomp (obimod_letterCable laws (X.obimod_projR t) (X.obimod_passR t) _)
        (obimod_otensor (X.obimod_projR t) (X.obimod_projR t')))
        (obimod_otensor (X.obimod_projR t') (X.obimod_projR t)),
      wordRd_ocomp laws (obimod_otensor (X.obimod_projR t) (X.obimod_projR t'))
        (obimod_letterCable laws (X.obimod_projR t) (X.obimod_passR t) _),
      wordRd_otensor laws (X.obimod_projR t) (X.obimod_projR t'),
      wordRd_otensor laws (X.obimod_projR t') (X.obimod_projR t),
      wordRd_letterCable laws (X.obimod_projR t) (X.obimod_passR t), Category.assoc]
  rw [← Category.assoc _ (wcm hY t t'), PP_und hY t t', Category.assoc, hc]
  exact (cross_cable hY t t').trans (cross_core hY t t')

/-- The self part of the whole datum at a type is the cut crossing map. -/
theorem wholeAt_self (t : X.WT) :
    (wholeAt hY t).self = cutBy (wordCentral laws (X.z_central t.1 t.2.2.2)) (wcm hY t t) := by
  unfold wcm
  rw [RangeVacua.wholeCrossMap_self]
  rfl

/-- **The self-crossing of a whole type reads as the self-passage of its whole lift.** -/
theorem wordRd_cross_self (t : X.WT) : wordRd laws (X.wholeLifts.cross t t) = (wholeAt hY t).self := by
  rw [← (wholeAt hY t).self_supp, wholeAt_e, wholeAt_self hY, cutBy_PP hY, wordRd_cross hY]

/-- The crossing maps are inverse on the block projections. -/
theorem wcm_inv (t t' : X.WT) : wcm hY t t' ≫ wcm hY t' t =
    (wordRd laws (X.Q t.1 t.2.1) ⊗ₘ wordRd laws (X.Q t.1 t.2.2.1)) ⊗ₘ
      (wordRd laws (X.Q t'.1 t'.2.1) ⊗ₘ wordRd laws (X.Q t'.1 t'.2.2.1)) := by
  have h := congrArg Corner.und
    ((Vacua.rv hY).wholeCrossMap_inv ⟨t.1, t.2.1⟩ ⟨t.1, t.2.2.1⟩ ⟨t'.1, t'.2.1⟩ ⟨t'.1, t'.2.2.1⟩)
  simp only [Corner.und_comp, Corner.und_tensorHom, Vacua.rv_bQ, und_cQ] at h
  exact h

/-- The crossing map absorbs the block projections. -/
theorem wcm_supp (t t' : X.WT) : wcm hY t t' ≫
    ((wordRd laws (X.Q t'.1 t'.2.1) ⊗ₘ wordRd laws (X.Q t'.1 t'.2.2.1)) ⊗ₘ
      (wordRd laws (X.Q t.1 t.2.1) ⊗ₘ wordRd laws (X.Q t.1 t.2.2.1))) = wcm hY t t' := by
  have h := congrArg Corner.und
    ((Vacua.rv hY).wholeCrossMap_supp ⟨t.1, t.2.1⟩ ⟨t.1, t.2.2.1⟩ ⟨t'.1, t'.2.1⟩ ⟨t'.1, t'.2.2.1⟩)
  simp only [Corner.und_comp, Corner.und_tensorHom, Vacua.rv_bQ, und_cQ] at h
  have h' : ((wordRd laws (X.Q t.1 t.2.1) ⊗ₘ wordRd laws (X.Q t.1 t.2.2.1)) ⊗ₘ
      (wordRd laws (X.Q t'.1 t'.2.1) ⊗ₘ wordRd laws (X.Q t'.1 t'.2.2.1))) ≫ wcm hY t t' ≫
      ((wordRd laws (X.Q t'.1 t'.2.1) ⊗ₘ wordRd laws (X.Q t'.1 t'.2.2.1)) ⊗ₘ
        (wordRd laws (X.Q t.1 t.2.1) ⊗ₘ wordRd laws (X.Q t.1 t.2.2.1))) = wcm hY t t' := h
  have hP : ((wordRd laws (X.Q t'.1 t'.2.1) ⊗ₘ wordRd laws (X.Q t'.1 t'.2.2.1)) ⊗ₘ
      (wordRd laws (X.Q t.1 t.2.1) ⊗ₘ wordRd laws (X.Q t.1 t.2.2.1))) ≫
      ((wordRd laws (X.Q t'.1 t'.2.1) ⊗ₘ wordRd laws (X.Q t'.1 t'.2.2.1)) ⊗ₘ
        (wordRd laws (X.Q t.1 t.2.1) ⊗ₘ wordRd laws (X.Q t.1 t.2.2.1))) =
      (wordRd laws (X.Q t'.1 t'.2.1) ⊗ₘ wordRd laws (X.Q t'.1 t'.2.2.1)) ⊗ₘ
        (wordRd laws (X.Q t.1 t.2.1) ⊗ₘ wordRd laws (X.Q t.1 t.2.2.1)) := by
    simp only [MonoidalCategory.tensorHom_comp_tensorHom, wQ_idem hY]
  conv_lhs => rw [← h']
  simp only [Category.assoc]
  rw [hP, h']

/-- The tensor of two whole projections is idempotent. -/
theorem PP_idem (t t' : X.WT) : (wordRd laws (X.projR t) ⊗ₘ wordRd laws (X.projR t')) ≫
    (wordRd laws (X.projR t) ⊗ₘ wordRd laws (X.projR t')) = wordRd laws (X.projR t) ⊗ₘ wordRd laws (X.projR t') := by
  rw [MonoidalCategory.tensorHom_comp_tensorHom, Pt_idem hY, Pt_idem hY]

/-- The whole projection is the cut of the projections on the doubled host. -/
theorem Pt_eq (t : X.WT) : wordRd laws (X.projR t) = (wordRd laws (X.Q t.1 t.2.1) ⊗ₘ wordRd laws (X.Q t.1 t.2.2.1)) ≫
    Chains.unitLeft (wordCentral laws (X.z_central t.1 t.2.2.2)) (⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws) :=
  wordRd_projR t

/-- The cuts of the range projections of two types before a map leave through it and are absorbed after it. -/
theorem PPr_cut_pass (t t' : X.WT) (f : (⟨X.host t'.1 ++ X.host t'.1⟩ : WordCat laws) ⊗ ⟨X.host t.1 ++ X.host t.1⟩ ⟶
    (⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws) ⊗ ⟨X.host t'.1 ++ X.host t'.1⟩) :
    (wordRd laws (X.projR t') ⊗ₘ wordRd laws (X.projR t)) ≫ f ≫
      (wordRd laws (X.projR t) ⊗ₘ wordRd laws (X.projR t')) =
    ((wordRd laws (X.Q t'.1 t'.2.1) ⊗ₘ wordRd laws (X.Q t'.1 t'.2.2.1)) ⊗ₘ
      (wordRd laws (X.Q t.1 t.2.1) ⊗ₘ wordRd laws (X.Q t.1 t.2.2.1))) ≫ f ≫
      (wordRd laws (X.projR t) ⊗ₘ wordRd laws (X.projR t')) := by
  have hcomm : ∀ (s s' : X.WT), Chains.unitLeft (wordCentral laws (X.z_central s.1 s.2.2.2))
      ((⟨X.host s'.1 ++ X.host s'.1⟩ : WordCat laws) ⊗ ⟨X.host s.1 ++ X.host s.1⟩) =
      (⟨X.host s'.1 ++ X.host s'.1⟩ : WordCat laws) ◁
        Chains.unitLeft (wordCentral laws (X.z_central s.1 s.2.2.2)) ⟨X.host s.1 ++ X.host s.1⟩ := by
    intro s s'
    rw [cutL_tensor, whiskerLeft_cutL,
      (show Chains.unitLeft (wordCentral laws (X.z_central s.1 s.2.2.2)) (⟨X.host s'.1 ++ X.host s'.1⟩ : WordCat laws) =
        Chains.unitRight (wordCentral laws (X.z_central s.1 s.2.2.2)) ⟨X.host s'.1 ++ X.host s'.1⟩ from
        X.zW_comm _ _ _)]
  have hsplit : Chains.unitLeft (wordCentral laws (X.z_central t'.1 t'.2.2.2))
      (⟨X.host t'.1 ++ X.host t'.1⟩ : WordCat laws) ⊗ₘ
      Chains.unitLeft (wordCentral laws (X.z_central t.1 t.2.2.2)) (⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws) =
      Chains.unitLeft (wordCentral laws (X.z_central t'.1 t'.2.2.2))
        ((⟨X.host t'.1 ++ X.host t'.1⟩ : WordCat laws) ⊗ ⟨X.host t.1 ++ X.host t.1⟩) ≫
      Chains.unitLeft (wordCentral laws (X.z_central t.1 t.2.2.2))
        ((⟨X.host t'.1 ++ X.host t'.1⟩ : WordCat laws) ⊗ ⟨X.host t.1 ++ X.host t.1⟩) := by
    rw [MonoidalCategory.tensorHom_def, cutL_tensor, hcomm t t']
  have habs : Chains.unitLeft (wordCentral laws (X.z_central t'.1 t'.2.2.2))
      ((⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws) ⊗ ⟨X.host t'.1 ++ X.host t'.1⟩) ≫
      Chains.unitLeft (wordCentral laws (X.z_central t.1 t.2.2.2))
        ((⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws) ⊗ ⟨X.host t'.1 ++ X.host t'.1⟩) ≫
      (wordRd laws (X.projR t) ⊗ₘ wordRd laws (X.projR t')) =
      wordRd laws (X.projR t) ⊗ₘ wordRd laws (X.projR t') := by
    rw [cutL_tensor (z := wordCentral laws (X.z_central t.1 t.2.2.2)), ← MonoidalCategory.tensorHom_id,
      MonoidalCategory.tensorHom_comp_tensorHom, uL_Pt hY, Category.id_comp, hcomm t' t,
      ← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, uL_Pt hY, Category.id_comp]
  have hPP : wordRd laws (X.projR t') ⊗ₘ wordRd laws (X.projR t) =
      ((wordRd laws (X.Q t'.1 t'.2.1) ⊗ₘ wordRd laws (X.Q t'.1 t'.2.2.1)) ⊗ₘ
        (wordRd laws (X.Q t.1 t.2.1) ⊗ₘ wordRd laws (X.Q t.1 t.2.2.1))) ≫
      Chains.unitLeft (wordCentral laws (X.z_central t'.1 t'.2.2.2))
        ((⟨X.host t'.1 ++ X.host t'.1⟩ : WordCat laws) ⊗ ⟨X.host t.1 ++ X.host t.1⟩) ≫
      Chains.unitLeft (wordCentral laws (X.z_central t.1 t.2.2.2))
        ((⟨X.host t'.1 ++ X.host t'.1⟩ : WordCat laws) ⊗ ⟨X.host t.1 ++ X.host t.1⟩) := by
    rw [Pt_eq hY t', Pt_eq hY t, ← MonoidalCategory.tensorHom_comp_tensorHom, hsplit]
  rw [hPP]
  simp only [Category.assoc]
  rw [reassoc_of% (Chains.unitLeft_natural (wordCentral laws (X.z_central t.1 t.2.2.2)) f),
    reassoc_of% (Chains.unitLeft_natural (wordCentral laws (X.z_central t'.1 t'.2.2.2)) f), habs]

/-- **The crossings of two whole lifts are inverse on the ranges** (the law `cross_inv`). -/
theorem wordRd_cross_inv (t t' : X.WT) :
    wordRd laws (X.wholeLifts.cross t t') ≫ wordRd laws (X.wholeLifts.cross t' t) =
      wordRd laws (X.projR t) ⊗ₘ wordRd laws (X.projR t') := by
  have key : ((wordRd laws (X.projR t) ⊗ₘ wordRd laws (X.projR t')) ≫ wcm hY t t' ≫
      (wordRd laws (X.projR t') ⊗ₘ wordRd laws (X.projR t))) ≫
      ((wordRd laws (X.projR t') ⊗ₘ wordRd laws (X.projR t)) ≫ wcm hY t' t ≫
        (wordRd laws (X.projR t) ⊗ₘ wordRd laws (X.projR t'))) =
      wordRd laws (X.projR t) ⊗ₘ wordRd laws (X.projR t') := by
    simp only [Category.assoc]
    rw [reassoc_of% (PP_idem hY t' t), PPr_cut_pass hY t t' (wcm hY t' t), reassoc_of% (wcm_supp hY t t'),
      reassoc_of% (wcm_inv hY t t'), reassoc_of% (PP_Pin hY t t'), PP_idem hY t t']
  rw [wordRd_cross hY, wordRd_cross hY]
  exact key

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
